import Mechanicus.Core
/-! Numerals as exponents of an operation. A syntactic fragment of equations. -/
namespace TLM.Arith
inductive Term where
  | zero
  | succ (t : Term)
  | plus (t u : Term)
  | times (t u : Term)
def norm : Term → Nat
  | .zero => 0
  | .succ t => norm t + 1
  | .plus t u => norm t + norm u
  | .times t u => norm t * norm u
variable {A : Type}
def iter (f : A → A) : Nat → A → A
  | 0, x => x
  | n+1, x => f (iter f n x)
def run (f : A → A) : Term → A → A
  | .zero => id
  | .succ t => f ∘ run f t
  | .plus t u => run f u ∘ run f t
  | .times t u => iter (run f t) (norm u)
theorem add (f : A → A) (m n : Nat) (x : A) :
    iter f (m+n) x = iter f n (iter f m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem mul (f : A → A) (m n : Nat) (x : A) :
    iter f (m*n) x = iter (iter f m) n x := by
  induction n with
  | zero => simp [iter]
  | succ n ih => rw [Nat.mul_succ,add,ih]; rfl

theorem normalize (f : A → A) (t : Term) : run f t = iter f (norm t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih]; rfl
  | plus t u ih jh => rw [run,ih,jh]; exact funext fun x => (add f _ _ x).symm
  | times t u ih _ => rw [run,ih]; exact funext fun x => (mul f _ _ x).symm

theorem equations (t u : Term) :
    norm t = norm u ↔ ∀ (X : Type) (f : X → X), run f t = run f u := by
  constructor
  · intro h X f
    rw [normalize,normalize,h]
  · intro h
    have test (n : Nat) : iter Nat.succ n 0 = n := by
      induction n with
      | zero => rfl
      | succ _ ih => exact congrArg Nat.succ ih
    have e := congrFun (h Nat Nat.succ) 0
    rwa [normalize,normalize,test,test] at e
end TLM.Arith
