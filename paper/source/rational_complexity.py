from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, factorial, gcd, lcm, prod


POOLS = [
    ((0, 0), (0, 2), (1, 1)),
    ((0, 0), (0, 1), (0, 1), (0, -2)),
    ((0, 1), (1, 1), (1, 2), (1, 2)),
    ((0, 0), (0, -1), (1, 2), (1, 1)),
]


def entropy(rows, total):
    # 返回 exp(total * H(第二坐标 | 第一坐标))，全程只做整数和分数运算。
    marginal = Counter()
    for (condition, _), amount in rows.items():
        marginal[condition] += amount
    step, rem = divmod(total, marginal.total())
    assert rem == 0 and step > 0
    top = prod(n**n for n in marginal.values())
    bottom = prod(n**n for n in rows.values())
    return Fraction(top, bottom) ** step


def values(samples, coeffs, mod):
    rows = Counter()
    for draws in product(*samples):
        val = sum(c * x for c, (_, x) in zip(coeffs, draws, strict=True))
        rows[tuple(side for side, _ in draws), val % mod if mod else val] += 1
    return rows


def conditions():
    counts = Counter()
    for us, xs, mod, a, b in product(
        POOLS, POOLS, (0, 2, 3, 5), (-2, -1, 1, 3), ((1, -1), (1, 2), (1, -1, 2))
    ):
        if mod and any(x % mod == 0 for x in (a, *b)):
            continue
        one = []
        revised = []
        for (c, u), (s, x) in product(us, xs):
            v = u + a * x
            y = v % mod if mod else v
            one.append(((c, s), y))
            revised.append(((c, s, y), x))
        total = len(one) ** len(b)

        def phi(samples):
            return entropy(values([samples] * len(b), b, mod), total)

        def h(samples):
            return entropy(values([samples], (1,), mod), total)

        left = phi(us) * phi(xs)
        right = phi(one) * phi(revised)
        assert left >= right
        assert h(xs) * h(us) == h(one) * h(revised)
        counts["growth"] += 1
        counts["strict"] += left > right
    return counts


def repeated():
    counts = Counter()
    for xs, mod, a, b in product(POOLS, (0, 2, 3, 5), (-2, -1, 1, 3), (-3, -1, 1, 2)):
        if mod and (a % mod == 0 or b % mod == 0):
            continue
        total = len(xs) ** 6

        def h(*coeffs):
            return entropy(values([xs] * len(coeffs), coeffs, mod), total)

        base, two, three = h(1), h(1, 1), h(1, 1, 1)
        assert three * base <= two**2
        w = h(1, a, a, b, b)
        t = h(1, a, a, b, b, a)
        signal = h(1, a, a, b, b, a + b)
        plain = h(1, a + b)
        assert t >= max(three, w)
        assert plain <= signal
        assert signal * two**2 <= w * three**2
        assert plain * base <= t**2
        counts["repeated"] += 1
        counts["zero_sum"] += (a + b) % mod == 0 if mod else a + b == 0
        counts["same"] += (a - b) % mod == 0 if mod else a == b
    return counts


def correlation():
    points = tuple(product(range(3), repeat=2))
    counts = Counter()
    for mask in range(1, 2 ** len(points)):
        data = [(x, y) for i, (x, y) in enumerate(points) if mask & (1 << i)]
        for weights in ((1,) * len(data), tuple(1 + (x + y) % 2 for x, y in data)):
            mass = dict(zip(data, weights, strict=True))
            xs, ys = Counter(), Counter()
            for (x, y), n in mass.items():
                xs[x] += n
                ys[y] += n
            # 抽取给定 X 的 V 以及给定 Y 的 X'。
            law = {}
            for (x, y), n in mass.items():
                for v, u in points:
                    if (x, v) in mass and (u, y) in mass:
                        law[x, y, v, u] = Fraction(
                            n * mass[x, v] * mass[u, y], xs[x] * ys[y]
                        )
            scale = lcm(*(p.denominator for p in law.values()))
            total = scale * sum(weights)
            copies = Counter({z: p.numerator * (scale // p.denominator) for z, p in law.items()})
            assert copies.total() == total

            def h(function, given_x=False):
                rows = Counter()
                for (x, y, v, u), n in copies.items():
                    rows[x if given_x else 0, function(x, y, v, u)] += n
                return entropy(rows, total)

            hx = h(lambda x, y, v, u: x)
            hy = h(lambda x, y, v, u: y)
            hyx = h(lambda x, y, v, u: y, True)
            xy = hx * hyx
            for mod in (0, 3, 5):
                def r(t):
                    return t % mod if mod else t

                n0 = max(hx, hy, h(lambda x, y, v, u: r(x + y)))
                bridge = h(lambda x, y, v, u: r(u + v))
                for s in (-3, -1, 2, 4):
                    if r(s) in (0, 1):
                        continue
                    target = h(lambda x, y, v, u: r(x + s*y))
                    new_given_x = h(lambda x, y, v, u: r(u + s*y), True)
                    ks = h(lambda x, y, v, u: r(v - s*y), True) / hyx
                    k1 = h(lambda x, y, v, u: r(v - y), True) / hyx
                    d = n0**2 / target
                    assert d >= 1 and xy >= target
                    assert k1 <= d**3
                    assert bridge <= n0 * d**3
                    assert n0**2 / d**2 <= new_given_x <= bridge * ks
                    assert n0 <= d**5 * ks
                    assert ks <= (max(n0, target) ** 2 / xy) ** 3
                    counts["correlation"] += 1
                    counts["dependent"] += xy < hx * hy
    return counts


def words_and_boxes():
    counts = Counter()
    for k, degree in product(range(101), range(1, 81)):
        terms = 2**degree * comb(k + degree, k)
        assert terms <= (2 * (k + 1)) ** degree
        assert (k + 2) ** (4 * degree) >= terms**2 + 2
        counts["words"] += 1
        if degree >= 8 * (k + 1):
            half = (degree - 1) // 2
            assert 2 * half < degree <= 3 * half
            assert comb(5*k, k) <= 2 ** (5*k)
            if k:
                step = half // k
                assert 2 * half // step <= 4 * k
            counts["scales"] += 1
    for half in range(1, 9):
        base = 2**half
        for c in range(-base**2, base**2 + 1):
            v, u = divmod(c, base)
            assert u + base*v == c and max(abs(u), abs(v)) <= base
            counts["coefficients"] += 1
    for k in range(1, 11):
        for degree in range(1, 26):
            factor = 2 ** (degree - 1) * comb(k + degree - 1, k)
            t = factor + 1
            ps = [1 + 2*i*factorial(k)*t for i in range(1, k+1)]
            for i, p in enumerate(ps):
                assert gcd(p, prod(ps[:i])) == 1
            s = 2 * sum(Fraction(1, p**degree) for p in ps)
            assert s.denominator == prod(ps) ** degree
            assert s not in {0, 1, *(Fraction(1, p) for p in ps)}
            assert factor * prod(ps) ** (degree-1) < s.denominator
            counts["denominators"] += 1
    return counts


if __name__ == "__main__":
    for check in (conditions, repeated, correlation, words_and_boxes):
        print(check.__name__, dict(check()), flush=True)
