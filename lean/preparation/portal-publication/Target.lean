import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Prime.Defs

def avaglianoException (k : ℕ) : Prop :=
  0 < k ∧ ∀ b : ℕ, 2 ≤ b → b ^ 2 ≤ k →
    ¬ Nat.Prime ((Nat.digits b k).sum)

def wishpool_target_prop : Prop :=
  avaglianoException 1650 ∧
    ∀ k : ℕ, avaglianoException k → k ≤ 1650
