module

public import UniqueCFT.Lattice.Observation.CellSupport
public import UniqueCFT.Lattice.Mixing.Physical
public import UniqueCFT.Lattice.TwoPoint.Pointwise

/-! Spin mixing on physical supports of a sampled field. The constants
absorb all rounding and separation margins, but do not depend on the
window or on the location of the reflection plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Sampling Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology

/-- Dependence on finitely many exterior spins, with any outer cutoff. -/
def ReadsExterior {a : ℝ} (P : Grid a) (c : Point 2) (R : ℝ)
    (F : SpinConfiguration → ℝ) : Prop :=
  ∃ L : ℝ, Reads P {x | ‖x‖ ≤ L ∧ R ≤ dist x c} F

/-- Spin reversal parity is independent of the placement of a box. -/
def SpinEven (F : SpinConfiguration → ℝ) : Prop := ∀ σ, F (fun x => !σ x) = F σ

/-- A cell receives a factor r/R precisely when a reflection reverses
the reading. Order zero remains available on every exceptional cell. -/
def ReflectionChannel (o : Site) (F : SpinConfiguration → ℝ) (j : ℝ) : Prop :=
  j = 0 ∨ (j = 1 ∧ ∃ i, ∀ σ, F (σ ∘ siteReflection o i) = -F σ)

theorem ReflectionChannel.le_one {o : Site} {F : SpinConfiguration → ℝ} {j : ℝ}
    (h : ReflectionChannel o F j) : j ≤ 1 := by
  rcases h with h0 | ⟨h1, _⟩ <;> linarith

/-- Physical form of the one-box and two-box inequalities. The geometry
is chosen before the microscopic threshold. Afterwards the inequalities
hold for every reading, without any bound on its values. -/
structure PhysicalMixing (ν : CriticalState) (a : ℕ → ℝ) (q b J : ℝ) : Prop where
  mesh : IsVanishingMesh a
  separation : 2 ≤ b
  coeff : 0 < J
  exterior : ∀ r R : ℝ, 0 < r → 0 < R → b * r < R →
    ∀ᶠ n in atTop, ∀ (P : Grid (a n)) (c : Point 2) (o : Site), dist (latticePoint (a n) o) c ≤ a n →
      ∀ F H : SpinConfiguration → ℝ, Reads P (Metric.closedBall c r) F →
      ReadsExterior P c R H → SpinEven F → ∀ j, ReflectionChannel o F j →
      MixingBound ν.val.toMeasure F H (J * (r / R) ^ (q + j))
  boxes : ∀ r t d : ℝ, 0 < r → 0 < t → 0 < d → b * r < d → b * t < d →
    ∀ᶠ n in atTop, ∀ (P : Grid (a n)) (c : Point 2) (o : Site), dist (latticePoint (a n) o) c ≤ a n →
      d ≤ ‖c‖ → ∀ F H : SpinConfiguration → ℝ, Reads P (Metric.closedBall c r) F →
      Reads P (Metric.closedBall 0 t) H → SpinEven F → SpinEven H →
      ∀ j, ReflectionChannel o F j →
      MixingBound ν.val.toMeasure F H (J * (r / d) ^ (q + j) * (t / d) ^ q)

variable {a r d : ℝ} {c : Point 2} {o : Site}

/-- For the two-box estimate we can spend half the distance on rounding. -/
theorem center_separation (ha : 0 < a) (hd : 2 * a ≤ d)
    (ho : dist (latticePoint a o) c ≤ a) (hc : d ≤ ‖c‖) :
    2 * ⌊(d / 4) / a⌋₊ ≤ latticeRadius (0 - o) := by
  have h0 : 0 < d := by linarith
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_ofNat, ← mul_le_mul_iff_right₀ ha,
    ← site_distance ha]
  have hz : latticePoint a 0 = 0 := by ext; simp [latticePoint]
  have ht := dist_triangle (0 : Point 2) (latticePoint a o) c
  rw [dist_zero_left c] at ht
  rw [hz]
  have hf := (le_div_iff₀' ha).mp (Nat.floor_le (by positivity : 0 ≤ (d / 4) / a))
  linarith only [hd, hc, ho, ht, hf]

private theorem adjust_exterior {q j J R : ℝ} (hJ : 0 < J)
    (hr : 0 < r) (hR : 0 < R) (hj : j ≤ 1) :
    J * (2 * r / (R / 2)) ^ (q + j) ≤
      J * (4 : ℝ) ^ (q + 1) * (r / R) ^ (q + j) := by
  rw [show 2 * r / (R / 2) = 4 * (r / R) by ring,
    Real.mul_rpow (by norm_num) (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hJ.le) (by positivity)

private theorem adjust_boxes {q j J t : ℝ} (hJ : 0 < J)
    (hr : 0 < r) (ht : 0 < t) (hd : 0 < d) (hj : j ≤ 1) :
    J * (2 * r / (d / 4)) ^ (q + j) * (2 * t / (d / 4)) ^ q ≤
      J * (8 : ℝ) ^ (q + 1) * (8 : ℝ) ^ q * (r / d) ^ (q + j) * (t / d) ^ q := by
  rw [show 2 * r / (d / 4) = 8 * (r / d) by ring,
    show 2 * t / (d / 4) = 8 * (t / d) by ring,
    Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by norm_num) (by positivity)]
  have he := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8)
    (show q + j ≤ q + 1 by linarith)
  apply le_trans (le_of_eq _) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hJ.le) (by positivity))
      (by positivity)) (by positivity))
  ring

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel} {Δ : ℝ}

/-- The susceptibility and mirror comparisons yield both physical estimates
for the same scale-covariant tangent. -/
theorem exists_uniform_physicalMixing (ν : CriticalState) (Δ : ℝ) :
    ∃ b J : ℝ, 2 ≤ b ∧ 0 < J ∧ ∀ {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
      {K : CorrelationKernel}, IsSubsequentialScalingLimit ν p mesh μ → IsScaleCovariant μ Δ →
      RepresentsSeparatedMoments μ K → PhysicalMixing ν mesh (2 * Δ) b J := by
  obtain ⟨b, A, hb, ha, h1⟩ := exists_physical_exterior ν
  obtain ⟨k, D, hk, hd, h2⟩ := exists_physical_boxes ν
  let q := 2 * Δ
  let B := 8 * max (b : ℝ) k
  let J := max (A * (4 : ℝ) ^ (q + 1)) (D * (8 : ℝ) ^ (q + 1) * (8 : ℝ) ^ q)
  have hb' : 2 ≤ (b : ℝ) := by exact_mod_cast hb
  have hbB : 4 * (b : ℝ) ≤ B := by unfold B; linarith [le_max_left (b : ℝ) (k : ℝ)]
  have hkB : 8 * (k : ℝ) ≤ B := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hB : 2 ≤ B := by linarith
  have hJ : 0 < J := by unfold J; positivity
  refine ⟨B, J, hB, hJ, ?_⟩
  intro p mesh μ K hμ hs hK
  refine ⟨hμ.1, hB, hJ, ?_, ?_⟩
  · intro r R hr hR hsep
    have hsep' : (b : ℝ) * (2 * r) < R / 2 := by
      linarith only [hsep, mul_le_mul_of_nonneg_right hbB hr.le]
    have h := h1 hμ hs hK (by positivity) (by positivity) hsep'
      (tendsto_floor_distance hμ.1 (by positivity) tendsto_const_nhds)
      (tendsto_floor_distance hμ.1 (by positivity) tendsto_const_nhds)
    filter_upwards [h, hμ.1.2.eventually_le_const (by positivity : 0 < r / 2),
      hμ.1.2.eventually_le_const (by positivity : 0 < R / 4)] with n hn hrn hRn
    intro P c o ho F H hf hh he j hj
    obtain ⟨S, hS, hsr⟩ := hf.inside (hμ.1.1 n) (by linarith) ho
    obtain ⟨L, hL⟩ := hh
    obtain ⟨T, hT, htR⟩ := hL.outside (R := R) (L := L) (hμ.1.1 n) (by linarith)
      ho (fun _ hx => hx.1) (fun _ hx => hx.2)
    apply (hn o S T hsr htR F H hS hT he j hj).mono
    exact (adjust_exterior ha hr hR hj.le_one).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro r t d hr ht hD hsep hsep'
    have hsr : (k : ℝ) * (2 * r) < d / 4 := by
      linarith only [hsep, mul_le_mul_of_nonneg_right hkB hr.le]
    have hst : (k : ℝ) * (2 * t) < d / 4 := by
      linarith only [hsep', mul_le_mul_of_nonneg_right hkB ht.le]
    have h := h2 hμ hs hK (by positivity) (by positivity) (by positivity) hsr hst
      (tendsto_floor_distance hμ.1 (by positivity) tendsto_const_nhds)
      (tendsto_floor_distance hμ.1 (by positivity) tendsto_const_nhds)
      (tendsto_floor_distance hμ.1 (by positivity) tendsto_const_nhds)
    filter_upwards [h, hμ.1.2.eventually_le_const (by positivity : 0 < r / 2),
      hμ.1.2.eventually_le_const (by positivity : 0 < t / 2),
      hμ.1.2.eventually_le_const (by positivity : 0 < d / 2)] with n hn hrn htn hdn
    intro P c o ho hc F H hf hh he he' j hj
    obtain ⟨S, hS, hsR⟩ := hf.inside (hμ.1.1 n) (by linarith) ho
    have hz : dist (latticePoint (mesh n) 0) 0 ≤ mesh n := by
      have h0 : latticePoint (mesh n) 0 = 0 := by ext; simp [latticePoint]
      simpa only [h0, dist_self] using (hμ.1.1 n).le
    obtain ⟨T, hT, htR⟩ := hh.inside (hμ.1.1 n) (by linarith) hz
    have hsep'' := center_separation (hμ.1.1 n) (by linarith) ho hc
    apply (hn o 0 hsep'' S T hsR htR F H hS hT he he' j hj).mono
    exact (adjust_boxes hd hr ht hD hj.le_one).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)) (by positivity))

theorem exists_physicalMixing (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hs : IsScaleCovariant μ Δ) (hK : RepresentsSeparatedMoments μ K) :
    ∃ b J : ℝ, PhysicalMixing ν mesh (2 * Δ) b J := by
  obtain ⟨b, J, _, _, h⟩ := exists_uniform_physicalMixing ν Δ
  exact ⟨b, J, h hμ hs hK⟩

end UniqueCFT.Observation
end
