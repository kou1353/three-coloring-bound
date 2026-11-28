# Deterministic 3-Coloring in $O^*(1.32025^n)$

A self-contained mathematical proof, LaTeX manuscript, exact rational verifier, and Lean 4 formalization showing that **proper 3-colorability on $n$-vertex undirected graphs can be decided (and a proper 3-coloring constructed) deterministically in $O^*((5281/4000)^n) = O^*(1.32025^n)$ time**.

## Result & Context

| Bound | Reference | Notes |
|---|---|---|
| $O^*(1.3289^n)$ | Beigel & Eppstein (2005), [arXiv:cs/0006046](https://arxiv.org/abs/cs/0006046) | Published deterministic record |
| $O^*(1.3217^n)$ | Meijer (2023), [arXiv:2302.13644](https://arxiv.org/abs/2302.13644) | Refined bushy-forest analysis |
| $O^*(1.3204^n)$ | Yamano & Shibuya (Nov 2026), [arXiv:2611.03115v1](https://arxiv.org/abs/2611.03115v1) | Unrounded LP optimum lies strictly in $(1.32034, 1.32035)$ |
| **$O^*(1.32025^n)$** | **This repository** | Exact base $5281/4000$; improves reported $1.3204$ by $3/20000 = 0.00015$ |

## Core Idea

In the bushy-forest + residual-graph decomposition, a matched leaf pair has **2** valid ordered colorings when its tree parents share a color and **3** when they differ. Ordering the 4-leaf star ("special") roots and assigning each matched edge incident to a special tree to its last special root in the order lets us count each root's color jointly with its $k \le 4$ assigned matched edges. Summing over the 3 root colors yields at most $A_k = 2 \cdot 3^k + 2^k$, lowering the worst-case 4-edge count from $3 \cdot 3^4 = 243$ to $2 \cdot 3^4 + 2^4 = 178$. Because $A_k^4 \cdot 243^k \le (3^{1+k})^4 \cdot 178^k$ for every $0 \le k \le 4$, the saving $H_0 = 178/243$ propagates cleanly across all special roots and improves **both** width-decomposition terminal branches simultaneously.

The manuscript is self-contained, including an explicit deterministic width construction ($D_3/6 + O(1)$) and an explicit $(3,2)$-CSP solver with exact base $L = 2729/2000 = 1.3645$ (avoiding the $(1,6,7)$ recurrence gap in the 2000 preprint).

## Files

- [`paper.tex`](paper.tex) — Publication-ready LaTeX manuscript with complete proofs, TikZ schematic, exact LP dual certificate, deterministic width decomposition, and self-contained $(3,2)$-CSP solver.
- [`proof.md`](proof.md) — Self-contained Markdown proof and full verification transcripts.
- [`verify_bounds.py`](verify_bounds.py) — Zero-dependency Python 3.10+ exact rational verifier (8/8 LP dual column identities, all 43 CSP branching budgets, preprocessing budgets, old LP comparison, and finite adversarial tests across 33,868 labeled graphs through order 6, 12 sixteen-vertex graphs, and 4,728 recursive CSP instances).
- [`lean/`](lean/) — Lean 4.24.0 formalization (`RuleAudit.lean`, `MatchedRoots.lean`, `ColorBound.lean`): 36 theorems, zero `sorry`, standard axioms only (`propext`, `Quot.sound`, `Classical.choice`).

## Reproducing the Verification

### Python exact rational verifier
```bash
python3 verify_bounds.py
```

### Lean 4 formalization
```bash
cd lean
lake build
```
