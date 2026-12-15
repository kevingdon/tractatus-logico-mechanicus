import Mechanicus.Core
namespace TLM.Series
variable {A : Type}
def step (seed : A) (f : A → A) (P : A → Prop) (x : A) :=
  x = seed ∨ ∃ y, P y ∧ f y = x

inductive Generated (s : A) (f : A → A) : A → Prop where
  | base : Generated s f s
  | next {x} : Generated s f x → Generated s f (f x)

theorem least (s : A) (f : A → A) (P : A → Prop)
    (closed : ∀ x, step s f P x → P x) {x} (hx : Generated s f x) : P x := by
  induction hx with
  | base => exact closed _ (.inl rfl)
  | next _ ih => exact closed _ (.inr ⟨_,ih,rfl⟩)

theorem unfolds (s : A) (f : A → A) (x : A) :
    Generated s f x ↔ step s f (Generated s f) x := by
  constructor
  · intro h
    cases h with
    | base => exact .inl rfl
    | next h => exact .inr ⟨_,h,rfl⟩
  · rintro (rfl|⟨y,hy,rfl⟩)
    · exact .base
    · exact .next hy

/-- The local equation leaves every non-seed point free when f = id. -/
theorem slack (s : A) (P : A → Prop) :
    (∀ x, P x ↔ step s id P x) ↔ P s := by
  constructor
  · exact fun h => (h s).mpr (.inl rfl)
  · intro hs x
    constructor
    · exact fun h => .inr ⟨x,h,rfl⟩
    · rintro (rfl|⟨y,hy,rfl⟩)
      · exact hs
      · exact hy
end TLM.Series
