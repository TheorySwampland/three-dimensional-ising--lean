module

public import UniqueCFT.Entropy.Pressure.Slope
public import UniqueCFT.Entropy.WordTest
public import Mathlib.Basic.ENNReal.Inv

/-!
# Pressure of a testing algebra

Take the supremum over individual matrix factors, even for a testing
region whose mutual information is infinite. At a fixed positive step
the scaled charge is the supremum of the corresponding finite chords.
The right limit and the recovery limit both identify the same supremum.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge PulseWord.Algebra Filter Topology
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Profile → VonNeumannAlgebra H} {X F : VonNeumannAlgebra H}
    {g f : Profile} {s : ℝ}

def observe (Ω : H) (M : Profile → VonNeumannAlgebra H) (F : VonNeumannAlgebra H)
    (g : Profile) : ℝ := mutualInfo Ω F (M g)

def total (Ω : H) (M : Profile → VonNeumannAlgebra H) (X : VonNeumannAlgebra H)
    (g f : Profile) : ℝ≥0∞ :=
  ⨆ F, ⨆ _ : Factor F, ⨆ _ : F ≤ X, first (observe Ω M F) g f

def scaled (Ω : H) (M : Profile → VonNeumannAlgebra H) (X : VonNeumannAlgebra H)
    (g f : Profile) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal s⁻¹ * chargeAt Ω (M (g+s • f)) (M g) X

theorem first_le_total (hf : Factor F) (hx : F ≤ X) :
    first (observe Ω M F) g f ≤ total Ω M X g f :=
  le_iSup_of_le F (le_iSup_of_le hf (le_iSup_of_le hx le_rfl))

theorem total_le {r : ℝ≥0∞}
    (h : ∀ F, Factor F → F ≤ X → first (observe Ω M F) g f ≤ r) :
    total Ω M X g f ≤ r :=
  iSup_le fun F => iSup_le fun hf => iSup_le (h F hf)

theorem secant_eq (hs : 0 < s) :
    secantRate (observe Ω M F) g f s =
      ENNReal.ofReal s⁻¹ * change Ω F (M (g+s • f)) (M g) := by
  rw [secantRate, observe, observe, change, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hs.le)]

theorem scaled_eq (hs : 0 < s) :
    scaled Ω M X g f s =
      ⨆ F, ⨆ _ : Factor F, ⨆ _ : F ≤ X, secantRate (observe Ω M F) g f s := by
  simp only [scaled, chargeAt, ENNReal.mul_iSup, secant_eq hs]

theorem scaled_le_total (hs : 0 < s) : scaled Ω M X g f s ≤ total Ω M X g f := by
  rw [scaled_eq hs]
  exact iSup_le fun F => iSup_le fun hf => iSup_le fun hx =>
    (le_first hs).trans (first_le_total hf hx)

theorem charge_le_total : chargeAt Ω (M (g+f)) (M g) X ≤ total Ω M X g f := by
  simpa only [scaled, inv_one, ENNReal.ofReal_one, one_mul, one_smul] using
    (scaled_le_total (Ω := Ω) (M := M) (X := X) (g := g) (f := f) one_pos)

theorem scaled_tendsto (hg : Direction g) (hf : Direction f)
    (hv : ∀ F, Factor F → F ≤ X → Regular (observe Ω M F)) :
    Tendsto (scaled Ω M X g f) (𝓝[>] 0) (𝓝 (total Ω M X g f)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    simp only [total, lt_iSup_iff] at hr
    obtain ⟨F, hF, hx, hr⟩ := hr
    have h := (hv F hF hx).variation.limit hg hf
    filter_upwards [h.eventually_const_lt hr, self_mem_nhdsWithin] with s hs hpos
    rw [scaled_eq hpos]
    exact hs.trans_le (le_iSup_of_le F (le_iSup_of_le hF (le_iSup_of_le hx le_rfl)))
  · intro r hr
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (scaled_le_total hs).trans_lt hr

theorem first_tendsto {S : ℕ → VonNeumannAlgebra H}
    (hs : Matrices atTop S X) (ht : Transfers Ω atTop S X)
    (hm : ∀ s : ℝ, 0 < s → M (g+s • f) ≤ M g) (hx : Apart (M g) X) :
    Tendsto (fun n => first (observe Ω M (S n)) g f) atTop (𝓝 (total Ω M X g f)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    simp only [total, first, lt_iSup_iff] at hr
    obtain ⟨F,hF,hFX,s,hpos,hr⟩ := hr
    have hl : r < scaled Ω M X g f s := by
      rw [scaled_eq hpos]
      exact hr.trans_le (le_iSup_of_le F (le_iSup_of_le hF (le_iSup_of_le hFX le_rfl)))
    have hh := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal s⁻¹)
      (ht.tendsto hs (hm s hpos) hx) (Or.inr ENNReal.ofReal_ne_top)
    filter_upwards [hh.eventually_const_lt hl] with n hn
    exact hn.trans_le ((secant_eq hpos).symm.le.trans (le_first hpos))
  · intro r hr
    exact Eventually.of_forall fun n =>
      (first_le_total (hs.factor n) (hs.subset n)).trans_lt hr

end UniqueCFT.Entropy.Pressure
end
