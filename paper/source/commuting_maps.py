from collections import Counter
from itertools import product

from rational_complexity import POOLS, entropy


def add(x, y):
    return x ^ y


def compose(a, b):
    return tuple(a[b[x]] for x in range(4))


def maps():
    # 用 0,1,2,3 表示二元域上的二维向量。
    return [(0, x, y, add(x, y)) for x, y in product(range(4), repeat=2)]


def conditional(images, pool, a, r):
    left = Counter()
    right = Counter()
    conditioned = Counter()
    summed = Counter()
    for (s, x), (t, y), (c, u), (d, v) in product(pool, repeat=4):
        u_sum = add(u, r[v])
        x_sum = add(x, r[y])
        pair = (add(u, a[x]), add(v, a[y]))
        combined = add(pair[0], r[pair[1]])
        assert combined == add(u_sum, a[x_sum])
        side = s, t, c, d
        left[side, u_sum] += 1
        right[side, x_sum] += 1
        conditioned[(side, pair), x_sum] += 1
        summed[side, combined] += 1
    total = len(pool) ** 4
    assert entropy(left, total) * entropy(right, total) >= (
        entropy(conditioned, total) * entropy(summed, total)
    )
    images["conditional"] += 1


def noninvertible(images, pool, a, b):
    total = len(pool) ** 3
    first = Counter()
    first_two = Counter()
    all_three = Counter()
    mapped_two = Counter()
    mapped_three = Counter()
    combined = Counter()
    one_a = Counter()
    one_b = Counter()
    for (s, x), (t, y), (c, u) in product(pool, repeat=3):
        side = s, t, c
        pair = add(x, y)
        triple = add(pair, u)
        first[side, u] += 1
        first_two[side, pair] += 1
        all_three[side, triple] += 1
        mapped_two[side, a[pair]] += 1
        mapped_three[side, a[triple]] += 1
        combined[side, add(a[x], b[y])] += 1
        one_a[side, add(u, a[x])] += 1
        one_b[side, add(u, b[y])] += 1
    signal = entropy(mapped_three, total) * entropy(first_two, total)
    original = entropy(all_three, total) * entropy(mapped_two, total)
    assert signal <= original
    assert entropy(combined, total) * entropy(first, total) <= (
        entropy(one_a, total) * entropy(one_b, total)
    )
    images["pair"] += 1
    images["lost"] += signal < original
    images["singular_pair"] += len(set(a)) < 4 and len(set(b)) < 4


def main():
    counts = Counter()
    for data in POOLS:
        pool = tuple((s, x % 4) for s, x in data)
        for a, b in product(maps(), repeat=2):
            if compose(a, b) == compose(b, a):
                conditional(counts, pool, a, b)
                noninvertible(counts, pool, a, b)
    print(dict(counts))


if __name__ == "__main__":
    main()
