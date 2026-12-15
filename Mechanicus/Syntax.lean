import Mechanicus.Core
namespace TLM.Syntax
inductive SortCode where
  | obj | truth | arrow (a b : SortCode)
deriving DecidableEq
def size : SortCode → Nat
  | .obj | .truth => 1
  | .arrow a b => size a + size b + 1
theorem no_self (a b : SortCode) : a ≠ .arrow a b := by
  intro h
  have e := congrArg size h
  rw [size] at e
  omega

inductive Term where
  | symbol (name : Nat)
  | app (f arg : Term)
def check (σ : Nat → SortCode) : Term → Option SortCode
  | .symbol n => some (σ n)
  | .app f x => match check σ f, check σ x with
    | some (.arrow a b), some c => if a = c then some b else none
    | _, _ => none

theorem self_application (σ : Nat → SortCode) (t : Term) :
    check σ (.app t t) = none := by
  rw [check]
  cases h : check σ t with
  | none => rfl
  | some s =>
    cases s with
    | arrow a b => simp [no_self a b]
    | _ => rfl

/-- A single visible token admits different roles under different assignments. -/
theorem ambiguity :
    ∃ σ τ, check σ (.symbol 0) = some .obj ∧ check τ (.symbol 0) = some .truth :=
  ⟨fun _ => .obj,fun _ => .truth,rfl,rfl⟩
end TLM.Syntax
