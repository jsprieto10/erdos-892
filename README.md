# Rounding fractional primitive sets at every cutoff

Juan Sebastian Prieto · AI-generated research manuscript for independent review

[Proof and scope](PROOF.md) · [Research notes](RESEARCH.md) · [Finite checks](check.py)

For [Erdős problem 892](https://www.erdosproblems.com/892), the proposed new result is a universal rounding theorem. If nonnegative weights have sum at most one along each divisibility chain, a single primitive set can match their cumulative counts **at every cutoff** after an absolute multiplicative dilation. This would allow polynomial-size finite linear programs in the largest cutoff for arbitrary growing inputs, even when the demanded densities vanish.

The paper does not claim the first finite-prefix test. The gcd case and the fixed positive-density cutoff criterion are earlier results of Phal and Gemini, and OpenAI Codex for Cinna Davis's project, respectively. Sections 7–8 include their arguments with attribution. The proof of the new rounding theorem in §§2–6 does not assume those results.

Run `python3 -I check.py` from this directory. No external packages, input data or network are needed. Finite computations test individual steps, not the asymptotic theorem. In particular, the script exhausts all 32,768 subsets of the first 15 integers for the integrality gap, compares bipartite matching with direct antichain enumeration on 512 weight profiles, checks 197,376 half-open interval bounds on grids, and constructs two small families testing merging and the threshold rule. The huge asymptotic prime bands are not simulated. No formal proof or human review is claimed.
