# Dimensions of Okamoto graphs, their natural measures and level sets

Contact email <yuzhakovtimofei@gmail.com>

**Timofei Iuzhakov** · Preprint v1.0.0 · 14 December 2026

[Article and abstract](https://ppadfoot.github.io/okamoto-dimensions/) · [Read the paper (PDF)](https://ppadfoot.github.io/okamoto-dimensions/iuzhakov-okamoto-dimensions.pdf) · [LaTeX source](iuzhakov-okamoto-dimensions.tex) · [Lean 4 proofs](formalization/Okamoto/Limit.lean) · [Proof guide](formalization/README.md) · [Numerical certificates](checks/) · [BibTeX](CITATION.bib) · [Author website](https://ppadfoot.github.io/)

## Does the Hausdorff dimension of Okamoto’s graph always equal its box dimension?

**No.** The set of parameters where the two dimensions differ is countably infinite. The first example in an explicit family is the golden parameter $g=(\sqrt{5}-1)/2$. For the full graph the paper proves

$$
1.342796<\dim_H G_g<1.3487<1.3520<\dim_B G_g.
$$

The graph traced by a uniform random time has a different dimension. The induced measure has exact dimension between $1.2507510$ and $1.2507514$.

<p align="center"><img src="curve.svg" alt="The eighth polygonal approximation to the Okamoto function at the golden parameter. A dashed horizontal line marks height one half." width="560"></p>

At $g$ a level set of largest Hausdorff dimension occurs at height $1/2$. Its dimension is $\log u/\log 3$, where $u>1$ solves $u^3=u^2+2$. The Assouad dimension of the graph is one plus this value.

## The function and the dimension problem

For $0<a<1$, the Okamoto function $f_a$ is the continuous function on $[0,1]$ satisfying

$$
f_a\left(\frac{x+i}{3}\right)=V_i(f_a(x)),\qquad i=0,1,2,
$$

$$
V_0(y)=ay,\qquad V_1(y)=a+(1-2a)y,\qquad V_2(y)=1-a+ay.
$$

Write $G_a$ for its graph. When $a\le 1/2$ the function is nondecreasing and the graph has dimension one. In the rest of the discussion take $1/2<a<1$ and put $c=2a-1$ and $Z=4a-1$.

[McCollum, Theorem 5](https://arxiv.org/abs/1012.4228) claimed equality of Hausdorff and box dimensions throughout this range. [Allaart](https://arxiv.org/abs/1502.03374) pointed out a gap in the proof. [Prokaj and Bárány](https://doi.org/10.1017/prm.2025.10094) proved equality outside an exceptional set of parameters of Hausdorff dimension zero.

## Theorem 1. A formula at every parameter

Fix a length $n$ and a number $k$ of middle digits. Each ternary word $w$ of this type gives a vertical interval $V_w([0,1])$. Set

$$
R=a^{n-k}c^k,\qquad X=n\log 3,\qquad Y=-\log R.
$$

Let $M_j$ count these words for which the left endpoint of the vertical interval belongs to $[jR,(j+1)R)$. For every type with $Y<X$ form the number

$$
\frac{1}{Y}\log\left(\sum_{j:M_j>0}M_j^{Y/X}\right).
$$

Take the maximum of one and all these numbers and call it $D_n(a)$. On every interval $I$ of positive length in $[0,1]$,

$$
\dim_H G_I(f_a)=\dim_H G_a=\lim_{n\to\infty}D_n(a).
$$

Each finite count gives a lower bound after subtracting the error in Theorem 1. Theorems 10–12 give two-sided errors for specified algebraic families. The general formula does not provide a two-sided stopping rule for every algebraic input.

## Theorems 6 and 11. Which parameters are exceptional?

Choose independent digits with probabilities $(a,c,a)/Z$. Write $h_N$ for the Shannon entropy in nats of the **exact affine map** of a random word of length $N$, merging all coincidences and retaining the sign. Write $\chi=-(2a\log a+c\log c)/Z$. Theorem 6 proves

$$
\dim_H G_a=1+\frac{\log Z}{\log 3}
\quad\Longleftrightarrow\quad
h_N\ge N\chi\quad\text{for all }N\ge1.
$$

Every strict drop has a finite witness and requires $2a$ to be an algebraic integer. In particular every rational or transcendental parameter has the box formula. A coincidence alone does not establish a strict drop.

Theorem 11 gives a strict drop at each root in $(1/2,1)$ of

$$
a+a^2+\cdots+a^m=1,\qquad m\ge2.
$$

These roots decrease to $1/2$. The strict drops are precisely the discontinuities of the Hausdorff dimension as a function of $a$. Theorem 16 also gives a quantitative lower bound on Assouad dimension for each finite witness.

## Natural measures, restrictions and level sets

The paper distinguishes the full graph from the measure obtained by sampling time uniformly. On a time set of full length the graph can have strictly smaller Hausdorff dimension than on an interval. Theorems 18 and 20 describe all possible triples of Hausdorff and lower and upper box dimensions for compact time sets of positive length, separately for graphs and images.

| Results | Content |
| --- | --- |
| Theorems 1–2 | Finite counts and a general planar theorem with overlaps |
| Theorems 4 and 6 | Entropy rate and criterion for equality |
| Corollaries 7–8 | Arithmetic restriction, continuity and packing dimension |
| Theorems 9–12 | Golden example, infinite Pisot family and approximation errors |
| Theorem 13 and Corollaries 14–15 | Exact dimensions of natural measures and numerical enclosures |
| Theorem 16 and Corollary 17 | Assouad dimension and largest level set |
| Theorems 18–21 | Intervals, positive length, null sets, strict growth and permutations of branches |

## Lean 4 formalization

All numbered results of the paper are formalized in Lean 4 with Mathlib: among them the [counting limit and finite error](formalization/Okamoto/Limit.lean), the [entropy-rate theorem](formalization/Okamoto/RateMain.lean), the [strict golden gap](formalization/Okamoto/Exception.lean), the kernel-checked [golden certificates](formalization/Okamoto/LCert6.lean) of Theorem 10 and Corollary 15, the [Pisot family](formalization/Okamoto/Pis8.lean), the [Assouad dimension and largest slice](formalization/Okamoto/Assouad.lean) and the [general carpets](formalization/Okamoto/Carpet17.lean). The audit of 384 declarations uses only the standard axioms. See the [proof guide](formalization/README.md) and the [axiom audit](formalization/verified.log).

~~~sh
cd formalization
lake exe cache get
bash verify.sh
~~~

## Reproduce the paper and computations

Run these commands from the repository root with pdfLaTeX and Python 3.9 or newer. The computations use the Python standard library with assertions enabled.

~~~sh
sha256sum --check SHA256SUMS
pdflatex -halt-on-error iuzhakov-okamoto-dimensions.tex
pdflatex -halt-on-error iuzhakov-okamoto-dimensions.tex
cd checks
python3 certificate.py
python3 crosscheck.py
python3 measure_bounds.py
python3 audit.py
~~~

The [computation guide](checks/README.md) identifies which bounds each program certifies. The example counts use floating point for the final powers and logarithms.

## Companion papers

- [Hausdorff dimension of Weierstrass cosine graphs for real bases](https://github.com/ppadfoot/weierstrass-real-bases)
- [Hausdorff dimension of Takagi graphs for real bases](https://github.com/ppadfoot/takagi-real-bases)
- [Hausdorff dimensions of complex Weierstrass curves and their graphs for real bases](https://github.com/ppadfoot/complex-weierstrass-real-bases)
- [Hausdorff dimensions of the complex Riemann curve and its graphs](https://github.com/ppadfoot/riemann-curve-dimension)

## Manuscript preparation

The author used GPT (OpenAI) to test conjectures, derive and check formulas, draft arguments and develop the Lean formalization.

## How to cite this preprint

Timofei Iuzhakov (2026). *Dimensions of Okamoto graphs, their natural measures and level sets*. Preprint, version 1.0.0. [GitHub](https://github.com/ppadfoot/okamoto-dimensions) · [BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff)
