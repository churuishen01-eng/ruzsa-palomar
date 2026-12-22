# Ruzsa's conjecture on congruence-preserving sequences

> **未完成、不得提交 / INCOMPLETE — DO NOT SUBMIT**

**Review status.** The requester explicitly reports that no human has yet checked and understood this work. Only AI agents have reviewed it, supplemented by local tool checks. There has been no Palomar submission, verification or editorial review.

**Private technical draft.** The author and responsible maintainer are Churui Shen. [formalization.yaml](formalization.yaml) records CC-BY-NC-4.0, and the root LICENSE contains the legal text. Updated metadata has not been revalidated. Source relationships and rights still need review. No approval to release this project is recorded.

## What the three declarations say

Take a sequence of integers $a_0,a_1,\ldots$. A positive step $k$ preserves congruences if $k$ divides $a_{n+k}-a_n$ at every $n\geq 0$. Write

$$
  \rho(a)=\limsup_{n\to\infty}|a_n|^{1/n}.
$$

Here $e=\exp(1)$. By *polynomial* we mean that there is one $P\in\mathbb Q[X]$ with $P(n)=a_n$ for **every** nonnegative integer $n$. The coefficients need not all be integers.

1. [`Ruzsa.primary_pseudo_polynomial`](Ruzsa/Proof.lean#L112) assumes congruence preservation at every **prime** step. If $\rho(a)<e$, the sequence is polynomial.
2. [`Ruzsa.ruzsa_conjecture`](Ruzsa/Proof.lean#L121) assumes congruence preservation at **all** positive steps and the same strict growth bound. Its conclusion follows from the first assertion because prime steps are included.
3. [`Ruzsa.ruzsa_sharpness`](Ruzsa/Sharpness.lean#L143) gives a sequence preserving all steps with $\rho(a)=e$ for which no such polynomial exists. The strict inequality matters even for the stronger congruence hypothesis.

For example, the sequence $6\binom n4$ distinguishes the hypotheses. At primes 2 and 3 all its terms vanish modulo the prime. At larger primes one may reduce the polynomial formula since $4!$ is invertible. The step 4 fails at $n=0$, since 4 does not divide 6.

## Meaning and scope

- The natural indices include zero. Both all-moduli declarations quantify over $k=0$ as well. This gives just $0\mid0$. The root at $n=0$ has no effect on the limit along the tails, but the value $a_0$ is included in the polynomial identity.
- The root is formed using integer absolute value, an extended nonnegative real base and real division in the exponent. Unbounded root growth cannot pass the strict bound. No extra analytic-continuation or singular-direction assumption is imposed.
- The third named theorem records the upper limit and rules out a global polynomial. The stronger interval bounds, ordinary limit and failure of eventual agreement in the companion account have separate lemmas. They are not additional compared targets. The minimum in the two classes follows from the three statements.
- No uniform bound on the interpolation degree of arbitrary finite samples, and no irrationality result for Euler's constant, is claimed. This problem is distinct from polynomial Freiman–Ruzsa in additive combinatorics.
- The only allowed axioms are propositional extensionality (`propext`), the quotient soundness axiom (`Quot.sound`) and classical choice (`Classical.choice`). All three are reported for each proved target. There are no requested definition holes.

## Relation to the literature

[Delaygue and Rivoal, pp. 1 and 3–4](https://arxiv.org/pdf/2102.01534v2#page=3) state the all-moduli problem as Conjecture 1, record the prime-step condition in Definition 1, and ask for the prime-step conclusion in Conjecture 2. The paper supplies the questions. The proofs here are contained in the Lean development. The all-moduli problem is attributed there to I. Z. Ruzsa. The endpoint construction is related to [Hall's inductive construction](https://doi.org/10.1112/S002557930000838X), as discussed on p. 3 of Delaygue and Rivoal. [Delaygue, Theorem 1.1](https://arxiv.org/pdf/2502.13068v2#page=2) treats the prime-step conclusion under an extra bound on the number of singular directions. That hypothesis is absent from the two implications here.

An earlier private research note on finite samples proposed an approach via differential systems and reduction modulo primes. The infinite-sequence argument is developed here on its own. A companion manuscript explains the Lean work. Its Lemma 4.3 gives the tighter intermediate bound $p-1+rLq$, while the original `peak_bound` in [Ruzsa/Pivot.lean](Ruzsa/Pivot.lean) gives $p+(r+1)Lq$ with $D=Lq$. The latter is sufficient. Neither bound is a new Comparator target. No theorem from a private note is imported as an axiom.

The working metadata describes these relationships as source-based. Humans responsible for the work must confirm that account before any release. No prior external Lean formalization of these three claims was identified in a limited search. This is not a priority claim. The earlier single-file and modular versions belong to this same project.

## Reproducibility

This directory contains the full modular proof. [Challenge.lean](Challenge.lean) imports Mathlib alone and has exactly three specification holes. [Solution.lean](Solution.lean) publicly imports [Ruzsa.lean](Ruzsa.lean) and thereby exposes the original declarations. Do not import the two modules together. They intentionally declare the same names. The comparison targets and axiom list are in [comparator.json](comparator.json).

With the pinned Lean 4.37.1 toolchain, its dependency cache and bubblewrap available on Linux, the local checks are

```sh
lake build Challenge
lake build Solution
lake comparator --config=comparator.json --json
```

Warnings at the three Challenge holes are expected. A proof hole in a required Solution dependency would invalidate the comparison. A local verification is distinct from Palomar's own protected build, kernel policy and editorial process.

## Production, review and licence

Human instructions set the research problem, called for separate work on lemmas and requested a separate audit. Codex agents substantially contributed to mathematical exploration, proof writing, Lean implementation, testing and the English account. Additional agents reviewed statement alignment, dependency integrity and the proof export. The requester's directions do not constitute mathematical review. No human review or endorsement is claimed. No endorsement by the cited authors has been established. Exact human credit, responsibility, model records, source relationships and rights still require confirmation.

CC-BY-NC-4.0 was selected for this draft; the root LICENSE contains its legal text. Licences on tools, dependencies or cited works do not supply a licence for this repository.
