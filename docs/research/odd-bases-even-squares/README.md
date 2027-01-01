# All admissible odd bases for an even square

Let $m$ be even and let $b\ge2$ be odd. The base $b$ is admissible for $m^2$ and its digit sum is prime exactly when

$$
b=t^2-1,\qquad m=t b^e
$$

for an even integer $t\ge2$ and an integer $e\ge1$. Admissibility means $b^2\le m^2$, as in the frozen C685 statement. For example, $m=210$ and $b=35$ give $m^2=44100=35^3+35^2$, so the digit sum is two. The full C685 question remains open. Every even square whose root lies outside this family would need a witness in an even base. [Frozen C685 statement](https://github.com/lean4human/L4H-20261226-101423-C685-AvaglianoLargestPrimeDigitSumException/blob/863e022bc28e7ae402d6d4c18bc76c5c046829eb/lean/targets/proposition/Target.lean) · [Avagliano, OEIS A401001](https://oeis.org/A401001)

Since $b$ is odd, the digit sum has the parity of $m^2$. A prime sum must therefore be two. Its two place values are $b^i$ and $b^j$ for $i\le j$. If $i=j$, the number is twice an odd integer, which rules out divisibility by four. Hence $j>i$ and $m^2=b^i(1+b^{j-i})$. These factors are coprime and must each be squares. Writing $t^2=1+b^{j-i}$, we have even $t$ and

$$
(t-1)(t+1)=b^{j-i}.
$$

The two odd factors are coprime because their difference is two. Thus both are $(j-i)$-th powers. For $j-i\ge2$, distinct positive $(j-i)$-th powers differ by at least three. It follows that $j-i=1$ and $b=t^2-1$. Since $b$ lies strictly between $(t-1)^2$ and $t^2$, the fact that $b^i$ is a square forces $i=2e$. Finally $e=0$ would give $m=t<b$, so admissibility forces $e\ge1$. Conversely, when these conditions hold, the base-$b$ expansion of $m^2$ is two unit digits followed by $2e$ zeros, and $b\le m$.

The starting reduction and prime-base classification are due to `loning`, whose work also exhibits the composite family at $e=1$. The argument here proves the necessity for every odd base and all positive exponents. [Prior Lean proof and examples](https://github.com/lean4human/L4H-20261226-101423-C685-AvaglianoLargestPrimeDigitSumException/issues/2#issuecomment-8123041445)

## Verification

The theorem `AvaglianoOddBases.admissible_odd_base_iff` uses the same `Nat.digits` and base bound as the target. From the topic root, with dependencies installed, run the commands below. Lean 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` reported only `propext`, `Classical.choice` and `Quot.sound` for the theorem. The independent Python check compared the predicted classification to direct digit sums for 499,500 admissible pairs with even root at most 2000 and found 12 witnesses.

```sh
(cd lean/environment && lake env lean -j1 --trust=0 -DwarningAsError=true ../../docs/research/odd-bases-even-squares/OddBaseSquares.lean)
python3 docs/research/odd-bases-even-squares/check-witnesses.py
```
