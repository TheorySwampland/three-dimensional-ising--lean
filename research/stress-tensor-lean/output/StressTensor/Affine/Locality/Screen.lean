module

public import StressTensor.Affine.Locality.Geometry
public import StressTensor.Affine.Locality.Moment
import Mathlib.Tactic.Positivity

/-! Use the external-field estimate on a complete band with the small
patch deleted from the prior report. The data used to average the band
error are allowed an arbitrary visible mask. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open Filter MeasureTheory QFTModel.Ising3D UniqueCFT.Observation UniqueCFT.Overlap
open UniqueCFT.Transfer (shell)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {ν : CriticalState} {D : Finset Site} {α d l N : ℝ}
    {s m : ℕ} {b c : Site → ℝ} {o p : Site}

/-- A complete observed cube, at a specified minimum model strength. -/
def Full (ν : CriticalState) (s : ℕ) (α : ℝ) (D : Finset Site) (b : Site → ℝ)
    (p : Site) (m : ℕ) : Prop :=
  ∀ i, latticeRadius (i - p) ≤ 8*m →
    i ∈ D ∧ α ≤ varianceScale ν s * (b i)^2

theorem Dose.outside (h : Dose ν s d b) (B : Finset ↥D) :
    Dose ν s d (Locality.outside B b) :=
  Posterior.mask_le Bᶜ b h

theorem Dose.upper (h : Dose ν s d b) (hs : 0 < s) (i : Site) :
    varianceScale ν s * b i ^ 2 ≤ d :=
  (le_div_iff₀' (varianceScale_pos ν (Nat.cast_pos.mpr hs))).mp (h i)

def Screening (ν : CriticalState) (s : ℕ) (α d l N C : ℝ) : Prop :=
  ∀ (D : Finset Site) (b : Site → ℝ), Dose ν s d b →
  ∀ (o p : Site) (m : ℕ), 2*s ≤ m → Full ν s α D b p m →
  ∀ (T : Finset Site), Band o p m T → ∀ S : Finset ↥D,
  let B := Norm.patch D s l o
  ∃ (r : ℕ) (e : Space D → ℝ), shell p r ⊆ stencil D ∧
    (∀ i ∈ shell p r, l * s ≤ (latticeRadius (i-o) : ℝ)) ∧
    Measurable e ∧ (∀ y, 0 ≤ e y) ∧
    RpowBound (Norm.outerLaw ν D b B S) e 8 ((C * ((m:ℝ)/s)^(-N))^8) ∧
    ∀ (c : Site → ℝ) (y z : Space D), DiffersOn T (outside B b) c y z →
      Comparison ν (support B) T p r (outside B b) c y z (e y)

theorem screening (ν : CriticalState)
    (hα : 0 < α) (hd : 0 < d) (hl : l ≤ 1) (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, Screening ν s α d l N C := by
  obtain ⟨n, C, hn, hC, h⟩ := Local.Screen.exists_relative ν 8 (by decide) hα hd hN
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop n] with s hs
  have hs' : 0 < s := by omega
  intro D b hb o p m hm hf T hT S
  let B := Norm.patch D s l o
  let b' := outside B (Amplified.mask S b)
  have hb' : Dose ν s d b' := Dose.outside (Posterior.mask_le S b hb) B
  have hlower (i : Site) (hi : 3*m + m ≤ latticeRadius (i-p))
      (hj : latticeRadius (i-p) + m ≤ 8*m) (_ : ∀ j, i j % 2 = 0) :
      i ∈ D ∧ α ≤ varianceScale ν s * outside B b i ^ 2 := by
    obtain ⟨hiD, hbi⟩ := hf i (by omega)
    refine ⟨hiD, ?_⟩
    have hnot : (⟨i, hiD⟩ : ↥D) ∉ B :=
      hT.exterior hm hs' hl (by change 4*m ≤ latticeRadius (i-p); omega)
        (by change latticeRadius (i-p) ≤ 7*m; omega)
    rw [show outside B b i = b i by
      simpa only [ite_eq_right hnot] using outside_apply b B ⟨i, hiD⟩]
    exact hbi
  obtain ⟨e, me, he, he8, hrel⟩ := h D (outside B b) b' p (3*m) (8*m) m s
    (Nat.cast_le.mpr hs) (by omega) (by omega) le_rfl
    (fun i _ => (hb.outside B).upper hs' i) hlower (fun i _ => hb'.upper hs' i)
  obtain ⟨r, hr, hr', ht, ht'⟩ := hT.choose_shell hm hs' hl (fun i hi => (hf i hi).1)
  refine ⟨r, e, hr, hr', me, he, ?_, fun c y z hc =>
    ⟨ht', hc, hrel _ T ht c y z hc⟩⟩
  have houter : Norm.outerLaw ν D b B S = Local.reportLaw (prior ν D) (signal D b') := by
    have heq : (fun ω => select B 0 (select S (signal D b ω) 0)) = signal D b' := by
      funext ω
      rw [Amplified.select_signal, ← outside_signal]
    rw [Norm.outerLaw, heq]
  rw [houter]
  have hm' : 0 < m := by omega
  refine he8.mono (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _))
      (neg_nonpos.mpr hN)) hC.le) _)

end StressTensor.Affine.Locality
end
