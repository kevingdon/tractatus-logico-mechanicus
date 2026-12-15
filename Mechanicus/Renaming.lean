import Mechanicus.Identity
namespace TLM.IdFree
variable {D E I : Type}

/-- An explicit isomorphism of relational presentations. -/
structure Iso (R : D → D → Prop) (S : E → E → Prop) where
  f : D → E
  g : E → D
  left : ∀ x, g (f x) = x
  right : ∀ x, f (g x) = x
  rel : ∀ x y, S (f x) (f y) ↔ R x y

theorem rename {R : D → D → Prop} {S : E → E → Prop}
    (i : Iso R S) (p : Src I) (ρ : I → D) :
    readS S p (i.f ∘ ρ) ↔ readS R p ρ := by
  induction p with
  | rel => exact i.rel _ _
  | eq =>
    simp only [readS,Function.comp_apply]
    exact ⟨fun h => by simpa only [i.left] using congrArg i.g h,congrArg i.f⟩
  | neg _ ih => exact not_congr (ih ρ)
  | and _ _ ih jh => exact and_congr (ih ρ) (jh ρ)
  | ex p ih =>
    have k (x : D) := ih (extend ρ x)
    have l (x : D) : i.f ∘ extend ρ x = extend (i.f ∘ ρ) (i.f x) := by
      funext a; cases a <;> rfl
    simp only [readS]
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨i.g y,(k _).mp ?_⟩
      rwa [l,i.right]
    · rintro ⟨x,hx⟩
      exact ⟨i.f x,by rw [← l]; exact (k _).mpr hx⟩

theorem closed (R : D → D → Prop) (p : Src Empty) :
    readD R (compile p id) Empty.elim ↔ readS R p Empty.elim :=
  correct R p id Empty.elim (fun {x} => nomatch x)

/-- Test of both branches. A singleton cannot supply a second distinct witness. -/
def two : Src Empty := .ex (.ex (.neg (.eq none (some none))))
theorem two_iff (R : D → D → Prop) :
    readD R (compile two id) Empty.elim ↔ ∃ x y : D, y ≠ x := by
  rw [closed]
  rfl

/-- A formula in an infinite context can use only a bounded set
of individual indices when the source is a finite expression. -/
def limit : {I : Type} → Src I → (I → Nat) → Nat
  | _, .rel x y, n | _, .eq x y, n => max (n x) (n y) + 1
  | _, .neg p, n => limit p n
  | _, .and p q, n => max (limit p n) (limit q n)
  | _, .ex p, n => limit p (extend n 0)

theorem finite_names (R : D → D → Prop) (p : Src I)
    (n : I → Nat) (ρ τ : I → D)
    (h : ∀ i, n i < limit p n → ρ i = τ i) :
    readS R p ρ ↔ readS R p τ := by
  induction p with
  | rel x y | eq x y =>
    simp only [limit] at h
    rw [readS,readS,h x (by omega),h y (by omega)]
  | neg p ih => exact not_congr (ih n ρ τ h)
  | and p q ih jh =>
    exact and_congr (ih n ρ τ fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _)))
      (jh n ρ τ fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _)))
  | ex p ih =>
    simp only [readS]
    apply exists_congr
    intro x
    apply ih (extend n 0)
    intro i hi
    cases i with
    | none => rfl
    | some i => exact h i hi

/-- A single finite formula cannot check exhaustiveness of the free names
on the natural numbers. Vary only the tail of their interpretation. -/
theorem no_exhaustive_test (R : Nat → Nat → Prop) :
    ¬ ∃ p : Src Nat, ∀ ρ : Nat → Nat, readS R p ρ ↔ ∀ d, ∃ i, ρ i = d := by
  rintro ⟨p,h⟩
  let k := limit p id
  let τ := fun i => if i < k then i else k
  have he := finite_names R p id id τ (by intro i hi; change i < k at hi; simp [τ,hi])
  obtain ⟨i,hi⟩ := (h τ).mp (he.mp ((h id).mpr (fun d => ⟨d,rfl⟩))) (k+1)
  unfold τ at hi
  split at hi <;> omega

def red (a _ : Bool) := a = true
def blue (a _ : Bool) := a = false
def swap : Iso red blue where
  f := Bool.not
  g := Bool.not
  left := Bool.not_not
  right := Bool.not_not
  rel := by intro a b; cases a <;> simp [blue,red]

theorem labels_matter :
    (∀ p : Src Empty, readS red p Empty.elim ↔ readS blue p Empty.elim) ∧
    red true true ∧ ¬ blue true true := by
  refine ⟨fun p => ?_,rfl,by simp [blue]⟩
  have h := rename swap p Empty.elim
  rw [show swap.f ∘ (Empty.elim : Empty → Bool) = Empty.elim by
        funext i; exact nomatch i] at h
  exact h.symm

/-- 5.535. Distinct names indexed by Nat preclude a finite exhaustive list.
Proof by deleting the first entry and shifting the stream past its preimage. -/
theorem infinite_names (xs : List D) (f : Nat → D) (inj : Distinct f) :
    ∃ n, f n ∉ xs := by
  induction xs generalizing f with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    by_cases h : ∃ n, f n = x
    · obtain ⟨k,rfl⟩ := h
      obtain ⟨n,hn⟩ := ih (fun i => f (k+1+i)) (by
        intro a b e
        have he : k+1+a = k+1+b := inj e
        omega)
      refine ⟨k+1+n,fun e => ?_⟩
      rcases List.mem_cons.mp e with he | he
      · have bad := inj he
        omega
      · exact hn he
    · obtain ⟨n,hn⟩ := ih f inj
      exact ⟨n,fun e => (List.mem_cons.mp e).elim (fun a => h ⟨n,a⟩) hn⟩
end TLM.IdFree
