# Finiteness of integer shifts taking five factorials to squares

**Qiyuan Ma**  
Shanghai Jiao Tong University  
[ORCID 0009-0000-9532-0821](https://orcid.org/0009-0000-9532-0821) · [mqyqwerty@sjtu.edu.cn](mailto:mqyqwerty@sjtu.edu.cn)

[Read the manuscript](five-factorials.pdf) · [View the LaTeX source](main.tex) · [Inspect the consistency checks](checks.py)

## Result

For an integer $A$, let $N(A)$ be the number of positive integers $n$ for which $n!+A$ is a positive square. The manuscript proves that only finitely many integers $A$ have $N(A)\ge 5$.

Combining this with [Ulas, Theorem 2.3](https://doi.org/10.1017/S0004972712000512) gives

$$3\le\limsup_{|A|\to\infty}N(A)\le 4.$$

Whether any shift gives four positive solutions remains open in this work. The argument supplies no numerical cutoff for the finite exceptional set.

## Proof guide

- Section 2 derives height bounds for a single solution and for rational targets of small height.
- Sections 3 and 4 establish simultaneous valuation congruences for several comparable factorials.
- Section 5 bounds the height of a cross-ratio in two ways. One uses a blow-up, the other a double cover with four branch points.
- Section 6 brings all five indices into the same range and compares the coefficients 3 and 5/2 in the final height inequality.

The principal external input is [OpenAI, Theorem A](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), used over the rationals in dimension at most five. [Andrew Sutherland's report](https://math.mit.edu/~drew/vojta/) describes checks on the external Lean proofs. The new arguments in this manuscript are mathematical proofs in prose and have not been formally verified or independently refereed.

## Build

Run the following commands from this directory with a current TeX Live or MiKTeX distribution. The bibliography is embedded.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

The source uses the article class, T1 font encoding, Latin Modern, amsmath, amssymb, url and xcolor. It has no external images or bibliography databases.

## Finite checks

Run `python -B checks.py` with Python 3.10 or later, using the standard library. Keep assertions enabled. Expected output follows.

```text
Moving-target bases and differential identities: 392
Cross-ratios and four-factor gcd bounds: 19683
Triangular digit changes, including composite moduli: 24
Shifts with at least two tested indices in the sample: 30
```

These are finite algebra checks. They cannot certify the height inequalities or the limiting arguments.

## Provenance

OpenAI's Codex generated the proof strategy, derivations and text in an interactive session. A human posed the question and directed the investigation. The manuscript contains the full disclosure. A bibliographic record for this draft is in [CITATION.bib](CITATION.bib).

