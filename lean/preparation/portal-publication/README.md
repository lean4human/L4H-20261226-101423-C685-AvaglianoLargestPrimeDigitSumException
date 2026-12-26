# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is 1650 the largest exception to prime digit sums in bases giving at least three digits

## Original statement

    Is $1650$ the greatest positive integer $k$ for which no base $b$ with $2\le b\le\lfloor\sqrt{k}\rfloor$ gives a prime digit sum? This asks both that $1650$ is an exception and that every $k>1650$ has at least one such base with a prime digit sum.

## Source or original work

    Guido Avagliano proposed the maximum in October 2026. Paul G Roberts extended the finite search. JeremyDevs stated the upper bound in Open Math Agents and Deldor14 gave a conditional reduction. The trureturing registration explicitly includes membership of the proposed maximum.

## Definitions and assumptions

    For a positive integer $k$, use every integer base $b$ with $2\le b\le\lfloor\sqrt{k}\rfloor$. These are exactly the bases in which the usual representation of $k$ has at least three digits. Write $s_b(k)$ for the sum of those digits. Call $k$ an exception if none of these sums is prime. An empty range of bases is allowed, and $1$ is not prime.
