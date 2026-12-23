# Rounding fractional primitive sets at every cutoff

Juan Sebastian Prieto · AI-generated research manuscript for independent review

[Proof and scope](PROOF.md) · [Research notes](RESEARCH.md) · [Finite checks](check.py)

**Priority correction — 23 December 2026.** The rounding theorem and linear criterion for [Erdős problem 892](https://www.erdosproblems.com/892) were already available in [z0lw/erdos-892-chain-rounding, *Simultaneous rounding on the divisibility order*](https://github.com/z0lw/erdos-892-chain-rounding/tree/f695aef00526a6a08693d5c720477a4b4eab90f7), with Lean proofs dated 13 December 2026. We missed this work in the original submission and withdraw the claim of novelty. See the [public review of T4ZK37](https://erdosproblemaday.com/submission/t4zk37), which reports building the earlier proofs, not verifying this manuscript’s §§2–6 line by line.

This note presents a proof attempt for the already known result: if nonnegative weights have sum at most one along each divisibility chain, a single primitive set can match their cumulative counts **at every cutoff** after an absolute multiplicative dilation. This gives polynomial-size finite linear programs in the largest cutoff even when the demanded densities vanish.

The paper does not claim the first finite-prefix test. The gcd case and the fixed positive-density cutoff criterion are earlier results of Phal and Gemini, and OpenAI Codex for Cinna Davis's project, respectively. Sections 7–8 include their arguments with attribution. Sections 2–6 do not assume those results. We do not claim novelty for the proof method.

Run `python3 -I check.py` from this directory. No external packages, input data or network are needed. Finite computations test individual steps, not the asymptotic theorem. In particular, the script exhausts all 32,768 subsets of the first 15 integers for the integrality gap, compares bipartite matching with direct antichain enumeration on 512 weight profiles, checks 197,376 half-open interval bounds on grids, and constructs two small families testing merging and the threshold rule. The huge asymptotic prime bands are not simulated. The finite checks are not formal verification or human review of this proof attempt.
