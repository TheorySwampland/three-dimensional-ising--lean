module

public import IsingI.Wall.Scale
public import IsingI.Wall.Face
import IsingI.Barrier.Patch

/-! From a small wall response at one scale to the next. The finite
separator removes two powers of the transverse length from the bound
on the mixed pressure per unit area. -/

@[expose] public section
noncomputable section
namespace IsingI.Wall

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

open Filter

/-- On a sufficiently fine patch the pressure cost of each patch is
uniformly bounded, including for the singletons in the boundary strip. -/
theorem eventually_cross_upper (ν : CriticalState) {n r t : ℕ} (k : ℕ)
    {h : ℝ} (hh : 0 < h) (ht : 0 < t) (hw : AtLevel n (level ν r))
    (hb : FieldCap h (level ν (2*r)))
    (hsmall : 4 * level ν r < Real.sqrt (axialCorrelation ν (3*t) / 2) * Real.log (3/2)) :
    ∀ᶠ N : ℕ in atTop, cross N n k h ≤ 3200 / (t : ℝ)^2 * (N : ℝ)^2 := by
  let M := 2 * level ν r
  let q := axialCorrelation ν (3*t) / 2
  have hq : 0 < q := half_pos (ν.hasEnergyBound.axial_pos ν.selectionMMS _)
  have hl := level_pos ν r
  have hM : 0 ≤ M := by unfold M; positivity
  have hs : 2 * M < Real.sqrt q * Real.log (3/2) := by
    unfold M q
    linarith only [hsmall]
  have hM₂ : M^2 ≤ q := by
    have hlog : Real.log (3/2) ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos (show 0 < (3/2 : ℝ) by norm_num)]
    have hle : M ≤ Real.sqrt q :=
      (show M ≤ 2 * M by linarith only [hM]).trans
        (hs.le.trans (mul_le_of_le_one_right (by positivity) hlog))
    exact (pow_le_pow_left₀ hM hle 2).trans_eq (Real.sq_sqrt hq.le)
  have hle : level ν (2*r) ≤ level ν r :=
    Real.sqrt_le_sqrt (ν.selectionMMS.antitone (show r ≤ 2*r by omega))
  filter_upwards [eventually_patch ν n t ht] with N hcover
  obtain ⟨m, patch, hm, hc, hq'⟩ := hcover
  have hbound : cross N n k h ≤ 16 * (m : ℝ) * M^2 / q := by
    have hsep (x : ↥(box (2*N))) (hx : x ∈ {x : ↥(box (2*N)) | x.val 0 = (n : ℤ)}) :
        mean (J (box (2*N))) (wall (box (2*N)) + body N n k h) x ≤ M := by
      exact (mean_separator_le N k hh.le hw hb x hx).trans
        (by unfold M; linarith only [hl, hle])
    simpa only [cross, q, Finset.card_univ, Fintype.card_fin] using
      Barrier.patch_bound (J_nonneg _) (wall_nonneg _) (body_nonneg _ _ _ hh.le)
        (separates N n k h) hc hq' hsep hq hM hs
  refine hbound.trans ?_
  calc
    _ ≤ 16 * (m : ℝ) := (div_le_iff₀ hq).mpr (mul_le_mul_of_nonneg_left hM₂ (by positivity))
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [hm]

/-- The finitely many small transverse scales use the total wall dose.
At all larger scales a square cover bounds the cost per unit area by
a constant divided by the squared radius. -/
theorem exists_pressure_budget (ν : CriticalState) :
    ∃ B : ℝ, 0 < B ∧ ∀ r n k : ℕ, ∀ h : ℝ, 0 < h → AtLevel n (level ν r) →
      FieldCap h (level ν (2*r)) →
      (∀ i ∈ Finset.Ioc n (n+k), ¬AtLevel i (level ν (2*r))) →
      (k : ℝ) * (h * level ν (2*r) / 2) * (↑(2*r) : ℝ)^2 ≤ B := by
  obtain ⟨L, hL, hfrac⟩ := exists_width_fraction ν
  let B₁ := 25 * criticalBeta * (2 * (L : ℝ))^2
  let B₂ := 3200 * (4 * (L : ℝ))^2
  have hβ := criticalBeta_nonneg
  have h₁ : 0 ≤ B₁ := by unfold B₁; positivity
  have h₂ : 0 < B₂ := by unfold B₂; positivity
  refine ⟨B₁+B₂, by positivity, ?_⟩
  intro r n k h hh hw hb hbad
  by_cases hr : L ≤ r
  · obtain ⟨t, ht, htr, hs⟩ := hfrac r hr
    have hhi := width_of_cross hh (level_pos ν _) hb hbad
      (eventually_cross_upper ν k hh ht hw hb hs)
    have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
    have hle : (↑(2*r) : ℝ) ≤ 4 * (L : ℝ) * (t : ℝ) := by exact_mod_cast htr
    apply le_trans _ (le_add_of_nonneg_left h₁)
    calc
      _ ≤ 3200 / (t : ℝ)^2 * (4 * (L : ℝ) * (t : ℝ))^2 :=
        mul_le_mul hhi (pow_le_pow_left₀ (by positivity) hle _) (by positivity) (by positivity)
      _ = B₂ := by unfold B₂; field_simp
  · have hle : (↑(2*r) : ℝ) ≤ 2 * (L : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 (le_of_not_ge hr)
    exact (mul_le_mul (crude_width hh (level_pos ν _) hb hbad)
      (pow_le_pow_left₀ (by positivity) hle 2) (by positivity) (by positivity)).trans
        (le_add_of_nonneg_right h₂.le)

end IsingI.Wall
end
