module

public import StressTensor.Cone.Point
public import StressTensor.Orbit.Loading
import Mathlib.Data.List.Pairwise

/-! The same-orbit matrix elements vanish on a nonempty open chamber
for every contact of the two cones. The two approximation parameters
are chosen in order, with the width of the center windows fixed first. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter Metric MeasureTheory UniqueCFT.Radial UniqueCFT.Sampling UniqueCFT.Transfer
open StressTensor.Orbit StressTensor.Shear StressTensor.Separation
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ t ε : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {x y u : Space μ} {k : ℕ} {z : Config 2 k} {d : Fin k → Fin 4}
    {r : Realization ν p b μ} {seed : Seed}

theorem paired_bound (hL : Loading r seed) (hP : Products μ seed)
    (hl : Exclusion hμ hcf.1) (ht : 0 ≤ t)
    (hx : x ∈ sectionAtThree hμ hcf (chamberCone hμ r Δ)) (hy : Lowest hμ hcf y)
    (hd : Dual (sectionAtThree hμ hcf (chamberCone hμ r Δ)) y) (ho : ⟪x,y⟫ = 0)
    (hu : Mode hcf.1 Δ u) (hb : Color.Reads (Element.point hμ hcf.1 u))
    (hd' : ∀ i, d i ≠ 0) (hz : ∀ i, z i ∈ region t)
    (ha : Pairwise fun i j => Apart (z i) (z j)) (he : 0 < ε) :
    |exp (-3*t) * matrix (Element.matrix hμ hcf.1 x y u) (List.ofFn fun i => (d i,z i,z i))| ≤
      ∑ _g : Fin k → Fin 4, exp (-3*t) * ε := by
  have hev := eventually_all.mpr fun g => branch_estimate hx.2 hy hu hb ht seed hd' hz ha he g
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hz',hδ'⟩ := (hpos.and
    (((small_balls (region_open t) hz).and hev).filter_mono nhdsWithin_le_nhds)).exists
  change 0 < δ at hδ
  let f := fun i y => bump seed δ hδ (z i) y
  let R := ‖z‖ + δ
  have hR : 0 < R := add_pos_of_nonneg_of_pos (norm_nonneg _) hδ
  have hw : ∀ i, Window (d i) R (f i) := bump_window seed hδ hd' hz'
  have hf (i : Fin k) : tsupport (f i) ⊆ annulus t :=
    fun _ h => (hz' i (bump_subset seed hδ _ h)).2
  let s (n : ℕ) := (1/2:ℝ)^n
  have hs n : 0 < s n := pow_pos (by norm_num) _
  have hs' : Tendsto s atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)
  let M := exp (-3*t) * matrix (Element.matrix hμ hcf.1 x y u)
    (List.ofFn fun i => (d i,z i,z i))
  have hI := smooth_limit_zero hL hP hl ht hx hy hd ho hR hw hf s hs hs'
  have hh := (hI.sub_const M).abs
  rw [zero_sub,abs_neg] at hh
  apply le_of_tendsto hh
  obtain ⟨B,hB⟩ := border_bound hx.2 hy t
  filter_upwards [hs'.eventually_le_const hδ] with n hn
  dsimp only [M]
  rw [integral_smoothSum hμ seed _ _ hw hR (border_measurable _ _ _ _) hB,matrix_ofFn,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ =>
    hδ' g hδ hw hR (s n) (hs n) hn)

theorem paired_zero (hL : Loading r seed) (hP : Products μ seed)
    (hl : Exclusion hμ hcf.1) (ht : 0 ≤ t)
    (hx : x ∈ sectionAtThree hμ hcf (chamberCone hμ r Δ)) (hy : Lowest hμ hcf y)
    (hd : Dual (sectionAtThree hμ hcf (chamberCone hμ r Δ)) y) (ho : ⟪x,y⟫ = 0)
    (hu : Mode hcf.1 Δ u) (hb : Color.Reads (Element.point hμ hcf.1 u))
    (hd' : ∀ i, d i ≠ 0) (hz : ∀ i, z i ∈ region t)
    (ha : Pairwise fun i j => Apart (z i) (z j)) :
    matrix (Element.matrix hμ hcf.1 x y u) (List.ofFn fun i => (d i,z i,z i)) = 0 := by
  let s (n : ℕ) := (1/2:ℝ)^n
  have hs n : 0 < s n := pow_pos (by norm_num) _
  have hs' : Tendsto s atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)
  have h0 : Tendsto (fun n => ∑ _g : Fin k → Fin 4, exp (-3*t) * s n) atTop (𝓝 0) := by
    simpa only [mul_zero,Finset.sum_const_zero] using tendsto_finsetSum
      (Finset.univ : Finset (Fin k → Fin 4)) (fun _ _ => hs'.const_mul (exp (-3*t)))
  have h := ge_of_tendsto h0 (.of_forall fun n =>
    paired_bound hL hP hl ht hx hy hd ho hu hb hd' hz ha (hs n))
  exact (mul_eq_zero.mp (abs_nonpos_iff.mp h)).resolve_left (exp_pos _).ne'

theorem pairs_at_contact (hL : Loading r seed) (hP : Products μ seed)
    (hl : Exclusion hμ hcf.1) (ht : 0 ≤ t)
    (hx : x ∈ sectionAtThree hμ hcf (chamberCone hμ r Δ)) (hy : Lowest hμ hcf y)
    (hd : Dual (sectionAtThree hμ hcf (chamberCone hμ r Δ)) y) (ho : ⟪x,y⟫ = 0)
    (hu : Mode hcf.1 Δ u) (hb : Color.Reads (Element.point hμ hcf.1 u)) :
    pairs (Element.matrix hμ hcf.1 x y u) (region t) := by
  intro l hw ha
  let d := fun i => (l.get i).1
  let z := fun i => (l.get i).2
  have hd' i : d i ≠ 0 := (hw _ (l.get_mem i)).1
  have hz i : z i ∈ region t := (hw _ (l.get_mem i)).2
  have hp : Pairwise fun i j => Apart (z i) (z j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact ha.rel_get_of_lt h
    · exact fun g e he => ha.rel_get_of_lt h e g he.symm
  have h := paired_zero hL hP hl ht hx hy hd ho hu hb hd' hz hp
  rw [← List.ofFn_getElem_eq_map]
  exact h

end StressTensor.Cone
end
