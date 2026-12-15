import Mechanicus.Core
/-! 5.53. Compile inclusive binding to reuse of a name or binding of a fresh
object. At depth n from a closed root the context is Option iterated n times
over Empty, so the old-name disjunction has finitely many branches. -/
namespace TLM.IdFree
inductive Src : Type → Type 1 where
  | rel {I} (x y : I) : Src I
  | eq {I} (x y : I) : Src I
  | neg {I} (p : Src I) : Src I
  | and {I} (p q : Src I) : Src I
  | ex {I} (p : Src (Option I)) : Src I

inductive Dst : Type → Type 1 where
  | rel {J} (x y : J) : Dst J
  | bit {J} (b : Bool) : Dst J
  | neg {J} (p : Dst J) : Dst J
  | and {J} (p q : Dst J) : Dst J
  | split {J} (old : J → Dst J) (fresh : Dst (Option J)) : Dst J

variable {I J D : Type}
def extend (ρ : I → D) (d : D) : Option I → D
  | none => d
  | some i => ρ i

def readS (R : D → D → Prop) : {I : Type} → Src I → (I → D) → Prop
  | _, .rel i j, ρ => R (ρ i) (ρ j)
  | _, .eq i j, ρ => ρ i = ρ j
  | _, .neg p, ρ => ¬ readS R p ρ
  | _, .and p q, ρ => readS R p ρ ∧ readS R q ρ
  | _, .ex p, ρ => ∃ d, readS R p (extend ρ d)

def readD (R : D → D → Prop) : {J : Type} → Dst J → (J → D) → Prop
  | _, .rel i j, ρ => R (ρ i) (ρ j)
  | _, .bit b, _ => b
  | _, .neg p, ρ => ¬ readD R p ρ
  | _, .and p q, ρ => readD R p ρ ∧ readD R q ρ
  | _, .split old fresh, ρ => (∃ j, readD R (old j) ρ) ∨
      ∃ d, (∀ j, ρ j ≠ d) ∧ readD R fresh (extend ρ d)

def compile : {I : Type} → Src I → {J : Type} → [DecidableEq J] → (I → J) → Dst J
  | _, .rel i j, _, _, σ => .rel (σ i) (σ j)
  | _, .eq i j, _, _, σ => .bit (decide (σ i = σ j))
  | _, .neg p, _, _, σ => .neg (compile p σ)
  | _, .and p q, _, _, σ => .and (compile p σ) (compile q σ)
  | _, .ex p, _, _, σ => .split (fun j => compile p (extend σ j)) (compile p (Option.map σ))

def Distinct (ρ : J → D) := ∀ ⦃x y⦄, ρ x = ρ y → x = y

theorem correct (R : D → D → Prop) (p : Src I) [DecidableEq J]
    (σ : I → J) (ρ : J → D) (h : Distinct ρ) :
    readD R (compile p σ) ρ ↔ readS R p (ρ ∘ σ) := by
  induction p generalizing J with
  | rel => exact Iff.rfl
  | eq => simp only [compile,readD,readS,decide_eq_true_eq]; exact ⟨fun e => congrArg ρ e, fun e => h e⟩
  | neg p ih => exact not_congr (ih σ ρ h)
  | and p q ih jh => exact and_congr (ih σ ρ h) (jh σ ρ h)
  | ex p ih =>
    simp only [compile, readD, readS]
    have old (j : J) : readD R (compile p (extend σ j)) ρ ↔
        readS R p (extend (ρ ∘ σ) (ρ j)) := by
      rw [ih _ _ h, show ρ ∘ extend σ j = extend (ρ ∘ σ) (ρ j) by funext i; cases i <;> rfl]
    have fresh (d : D) (hd : ∀ j, ρ j ≠ d) :
        readD R (compile p (Option.map σ)) (extend ρ d) ↔
        readS R p (extend (ρ ∘ σ) d) := by
      have hi : Distinct (extend ρ d) := by
        intro x y e
        cases x <;> cases y
        · rfl
        · exact False.elim (hd _ e.symm)
        · exact False.elim (hd _ e)
        · exact congrArg some (h e)
      rw [ih _ _ hi, show extend ρ d ∘ Option.map σ = extend (ρ ∘ σ) d by funext i; cases i <;> rfl]
    constructor
    · rintro (⟨j,hj⟩ | ⟨d,hd,hp⟩)
      · exact ⟨ρ j,(old j).mp hj⟩
      · exact ⟨d,(fresh d hd).mp hp⟩
    · rintro ⟨d,hp⟩
      by_cases e : ∃ j, ρ j = d
      · obtain ⟨j,rfl⟩ := e
        exact .inl ⟨j,(old j).mpr hp⟩
      · have hd : ∀ j, ρ j ≠ d := fun j eq => e ⟨j,eq⟩
        exact .inr ⟨d,hd,(fresh d hd).mpr hp⟩
end TLM.IdFree
