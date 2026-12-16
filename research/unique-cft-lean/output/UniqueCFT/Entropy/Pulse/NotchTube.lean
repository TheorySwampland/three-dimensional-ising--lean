module

public import UniqueCFT.Geometry.Pulse.CapWindow
public import UniqueCFT.Entropy.Pulse.Platform
import Mathlib.Tactic.Linarith

/-! The local finite cost needed from an isolated straight tube. Only
one good radius in each admissible open interval is required. A single
rectangular witness then works for all smaller openings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse PulseWord.Algebra Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {L m e R : ℝ}

def shallowWindow (L m e : ℝ) : Set ℂ :=
  {z | m < z.re ∧ z.re < L-m ∧ 0 < z.im ∧ z.im < e}

theorem open_shallowWindow (L m e : ℝ) : IsOpen (shallowWindow L m e) := by
  simp only [shallowWindow,ofPred_and]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)) <;>
    exact isOpen_lt (by fun_prop) (by fun_prop)

theorem shallow_inside (hm : 0 < m) (he : e < R) :
    shallowWindow L m e ⊆ capWindow (2*R) L := by
  rintro z ⟨hx,hy,hu,hv⟩
  have hw : 0 ≤ capWidth (2*R) z.im := Real.sqrt_nonneg _
  exact ⟨hu,by linarith only [hu,hv,he],by linarith only [hm,hx,hw],
    by linarith only [hm,hy,hw]⟩

def IsolatedCost (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ {L m e r s : ℝ}, 0 < m → 2*m < L → 0 < e → e < r → r < s → 2*s*e < m^2 →
    ∃ R ∈ Ioo r s, chargeAt Ω (M (above 0)).commutant
      (M (capWindow (2*R) L)).commutant (M (shallowWindow L m e)) ≠ ⊤

theorem IsolatedCost.exists_window (h : IsolatedCost Ω M) (hR : 0 < R) :
    ∃ a L E e, 0 < e ∧ {z : ℂ | |z.re-L/2| < R ∧ 0 < z.im ∧ z.im < e} ⊆ E ∧
      E ⊆ capWindow a L ∧
      chargeAt Ω (M (above 0)).commutant (M (capWindow a L)).commutant (M E) ≠ ⊤ := by
  obtain ⟨t,ht,hc⟩ := h (L := 6*R) (m := R) (e := R/8) (r := R) (s := 2*R)
    hR (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith only [sq_pos_of_pos hR])
  refine ⟨2*t,6*R,shallowWindow (6*R) R (R/8),R/8,by linarith,?_,
    shallow_inside hR (by linarith only [hR,ht.1]),hc⟩
  rintro z ⟨hz,hz'⟩
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hz
  exact ⟨by linarith only [h₁,hR],by linarith only [h₂,hR],hz'⟩

theorem IsolatedCost.compare (h : IsolatedCost Ω M) (hΩ : ‖Ω‖ = 1)
    (hm : Monotone M) {r s : ℝ} (hp : 0 < m) (hl : 2*m < L)
    (he : 0 < e) (hr : e < r) (hs : r < s) (hx : 2*s*e < m^2)
    {O E : Set ℂ} (ho : ∀ R ∈ Ioo r s, capWindow (2*R) L ⊆ O)
    (hi : E ⊆ shallowWindow L m e) :
    chargeAt Ω (M (above 0)).commutant (M O).commutant (M E) ≠ ⊤ := by
  obtain ⟨t,ht,hc⟩ := h hp hl he hr hs hx
  have hu : M E ≤ M (capWindow (2*t) L) := hm (hi.trans (shallow_inside hp (hr.trans ht.1)))
  have hv : M E ≤ M (above 0) := hm fun _ hz => (hi hz).2.2.1
  have hb : Apart (M (above 0)).commutant (M E) := anti hv
  have hd : Apart (M (capWindow (2*t) L)).commutant (M E) := anti hu
  exact ne_top_of_le_ne_top hc
    ((chargeAt_le_of_interval hΩ le_rfl (anti (hm (ho _ ht))) hb hd).trans
      (chargeAt_mono _ _ _ (hm hi)))

end UniqueCFT.Entropy.Pulse
end
