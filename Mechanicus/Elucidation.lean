import Mechanicus.Core
/-! A yes/no question is live exactly when both answers have witnesses.
The test is relative to a list of live possibilities, possibly empty. -/
namespace TLM.Agenda
variable {W Q : Type}
def live (answer : Q → W → Bool) (ws : List W) (q : Q) :=
  ws.any (answer q) && ws.any (fun w => !(answer q w))
def clean (a : Q → W → Bool) (ws : List W) (qs : List Q) :=
  qs.filter (live a ws)
def agree (a : Q → W → Bool) (qs : List Q) (x y : W) :=
  ∀ q ∈ qs, a q x = a q y

theorem witnesses (a : Q → W → Bool) (ws : List W) (q : Q) :
    live a ws q = true ↔
    (∃ x ∈ ws, a q x = true) ∧ (∃ y ∈ ws, a q y = false) := by
  simp [live,List.any_eq_true]

theorem preserves (a : Q → W → Bool) (ws : List W) (qs : List Q)
    {x y : W} (hx : x ∈ ws) (hy : y ∈ ws) :
    agree a (clean a ws qs) x y ↔ agree a qs x y := by
  constructor
  · intro h q hq
    by_cases e : a q x = a q y
    · exact e
    apply h q
    apply List.mem_filter.mpr
    refine ⟨hq,(witnesses _ _ _).mpr ?_⟩
    cases ex : a q x <;> cases ey : a q y
    · exact False.elim (e (ex.trans ey.symm))
    · exact ⟨⟨y,hy,ey⟩,⟨x,hx,ex⟩⟩
    · exact ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    · exact False.elim (e (ex.trans ey.symm))
  · exact fun h q m => h q (List.mem_filter.mp m).1

theorem idempotent (a : Q → W → Bool) (ws : List W) (qs : List Q) :
    clean a ws (clean a ws qs) = clean a ws qs := by
  simp [clean,List.filter_filter]

theorem honest (a : Q → W → Bool) (ws : List W) (qs : List Q) :
    ∀ q ∈ clean a ws qs, live a ws q = true :=
  fun _ h => (List.mem_filter.mp h).2
end TLM.Agenda
