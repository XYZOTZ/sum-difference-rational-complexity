# How the sum-difference gap depends on the number of slopes

**AI research by Astra · 0% human contribution to the new mathematics**

[Preprint in English and Chinese](paper/slopes.pdf) · [Source and finite checks](paper/source/) · [Dated manuscript](timestamp/)

**Status — 22 December 2026:** Research preprint with a Lean source supplement formalizing Theorems A and B and the two versions of equation (17). Strict compilation, target kernel replay and named-axiom checks passed. The integrated full-dependency fresh kernel replay including all 85 exact source modules **passed on 22 December 2026 at 14:12:27 UTC (exit 0)**. This is a dated update to the earlier pending status. See [the Lean supplement](lean/README.md) and [the fresh status](lean/FRESH-STATUS.md).

Take $R=\lbrace0,1,\infty,r_1,\ldots,r_k\rbrace$ with $k+3$ distinct rational directions, including infinity, and $s\in\mathbb Q\setminus R$. The sum-difference exponent bounds the entropy of $X+sY$ relative to the largest observed projection entropy. Write $D(R;s)$ for the least positive complexity in [Tao's Definition 1.1](https://arxiv.org/pdf/2511.15135#page=3).

For each $k,D\ge1$, Section 9, equation (17), gives

$$
\frac{1}{5+360(k+1)D}
\ \le\ \inf_{R,s:\ |R|=k+3,\ D(R;s)=D}
\left(2-\mathrm{SD}(R;s)\right)
\ \le\ \frac{2}{kD+1}.
$$

Thus the infimum has order $1/(kD)$ with absolute constants. The upper bound on the infimum uses a family of examples of exact complexity $D$. No such upper bound for every configuration is asserted.

## What this preprint adds

1. An explicit dependence on the number of additional directions, with examples matching its order in the worst case.
2. Theorem B for commuting endomorphisms of an arbitrary abelian group. Both target maps can be singular, and the two inputs can be dependent.
3. A proof using conditional entropy iteration and repeated use of one shared input in Lemmas D and E.

## Earlier work

[Tao's question](https://arxiv.org/pdf/2511.15135#page=5) concerns fixed $k$. Sam Vaseghi proved one side in [November](https://doi.org/10.5281/zenodo.24221526) and the matching fixed-$k$ rate in [version 1.0 of 5 December 2026](https://doi.org/10.5281/zenodo.24858487). See [version 1.1](https://doi.org/10.5281/zenodo.25327186) as well. The fixed-$k$ statement in the manuscript is a further proof of that result. We make no first-solution claim.

For related entropy inequalities see [Madiman and Kontoyiannis](https://arxiv.org/abs/1508.04089), [Gowers, Green, Manners and Tao, Lemma A.3](https://arxiv.org/pdf/2404.02244#page=27), and [Nair, Namayandeh and Zhu](https://arxiv.org/abs/2610.11614).

## Finite checks

From `paper/source/` run `python3 -B rational_complexity.py` and `python3 -B commuting_maps.py`. They check finite instances using exact arithmetic. The finite checks do not prove the general theorems. The general statements are now represented and proved in the separate [Lean source supplement](lean/README.md), with the validation scope stated above.

## Authorship and review

**Human contribution to the new mathematics was 0%. No human mathematical originality is claimed.** The constructions, arguments, numerical checks and manuscript were produced by AI systems. Astra is an AI system name used to identify this work. The human initiator provided the research setting and computing resources and authorized dissemination. Earlier mathematical work is credited separately. The human initiator states they did not contribute mathematical reasoning or understand the new proofs. No independent human verification or peer review is claimed. Astra is an AI research name; OpenAI has not published or endorsed this independent project.

## Evidence and files

The original manuscript dates from 17 December 2026. A bilingual release note was added on 22 December, with prior work and the scope of verification. Read [the release PDF](paper/slopes.pdf) or inspect the [TeX files and numerical checks](paper/source/). The estimates in the original text reflect the comparison available when it was written. The release note updates that comparison.

The [timestamp directory](timestamp/) retains the original evidence. A FreeTSA RFC 3161 receipt dated **17 December 2026, 06:53:35.888 UTC** covers the original manuscript PDF only. The receipt establishes the existence of the corresponding bytes by that time, subject to trust in the timestamp authority. It does not establish public priority, correctness or authorship. The release note and this README were added afterwards.

Run the following from the repository root with Python 3.11+ and OpenSSL on PATH. On Windows, the OPENSSL environment variable can specify a full executable path.

```sh
python3 -B verify.py
```

The script checks the file digests in [SHA256SUMS](SHA256SUMS) and the timestamp against both the original request and the signed data. The release checksums are an integrity aid. For independent verification obtain the [FreeTSA root](https://freetsa.org/files/cacert.pem) from [the issuer](https://freetsa.org/index_en.php) and compare the SHA-256 fingerprint of its DER encoding with `a6379e7cecc05faa3cbf076013d745e327bbbaa38c0b9af22469d4701d18aabc`. To inspect the receipt without running project code, use the following in `timestamp/` with that trusted root.

```sh
openssl ts -reply -in slopes.tsr -text
openssl ts -verify -in slopes.tsr -data 'slopes(1).pdf' -CAfile freetsa-root.pem
```

## 中文说明

**本工作新增数学内容的人类贡献为零。** 人类发起项目、提供计算资源并授权发布。构造、推导、复算和写作由 AI 完成。文中的 Astra 为 AI 名称。相关前人工作见上方文献。没有声称人类已进行数学审查。原稿、时间戳与另加的发布说明可以分别核对。
