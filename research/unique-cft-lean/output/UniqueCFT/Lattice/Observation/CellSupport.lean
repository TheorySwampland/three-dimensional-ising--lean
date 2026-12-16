module

public import UniqueCFT.Lattice.Even.Cell
public import UniqueCFT.Lattice.Mixing.Test
public import UniqueCFT.Observation.CellNoise
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The sites seen by a local spin observable of a physical sampler.
The two rounding errors are kept explicit. In particular a finite exterior
test does not require any uniform estimate on the size of its support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Sampling Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_cast)

variable {a r R L : ℝ} {P : Grid a} {c : Point 2} {o : Site} {A B : Set (Point 2)}
    {F H : SpinConfiguration → ℝ}

/-- A local reading is determined by the spins sampled on a given set of
physical points. The set itself need not be measurable. -/
def Reads (P : Grid a) (A : Set (Point 2)) (F : SpinConfiguration → ℝ) : Prop :=
  ∀ σ τ, (∀ x ∈ A, σ (P.site x) = τ (P.site x)) → F σ = F τ

theorem Reads.mono (h : Reads P A F) (hab : A ⊆ B) : Reads P B F :=
  fun σ τ he => h σ τ fun x hx => he x (hab hx)

theorem Reads.sub (hf : Reads P A F) (hh : Reads P A H) : Reads P A (F - H) :=
  fun σ τ he => congrArg₂ (· - ·) (hf σ τ he) (hh σ τ he)

theorem Reads.comp (h : Reads P A F) (g : ℝ → ℝ) : Reads P A (g ∘ F) :=
  fun σ τ he => congrArg g (h σ τ he)

/-- Taking the noise average preserves locality on the spin factor. -/
theorem Reads.noiseMean {W : Type*} [MeasurableSpace W] {ν : Measure W}
    {U : SpinConfiguration × W → ℝ}
    (h : ∀ᵐ w ∂ν, Reads P A (fun σ => U (σ, w))) :
    Reads P A (Observation.noiseMean ν U) := by
  intro σ τ he
  exact integral_congr_ae (h.mono fun _ hw => hw σ τ he)

/-- The sampled spin pairing uses only the support of its bounded window. -/
theorem reads_readout (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    {f : Point 2 → ℝ} (hs : ∀ x, ‖x‖ ≤ L → f x ≠ 0 → x ∈ A) :
    Reads P A (readout ν p P L f) := by
  intro σ τ he
  unfold readout
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_mem_ball L] with x hx
  by_cases h : f x = 0
  · rw [h, zero_mul, zero_mul]
  · simp only [spinValue, he x (hs x hx h)]

/-- A bounded physical support yields a genuine finite spin cylinder. -/
theorem Reads.finite (h : Reads P A F) (ha : 0 < a) (hc : ∀ x ∈ A, ‖x‖ ≤ L) :
    ∃ S : Finset Site, SpinLocal S F ∧ ∀ z ∈ S, ∃ x ∈ A, P.site x = z := by
  obtain ⟨T, ht⟩ := P.exists_cover ha L
  have hfin : (P.site '' A).Finite := T.finite_toSet.subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact ht x (hc x hx))
  refine ⟨hfin.toFinset, ?_, fun _ hz => hfin.mem_toFinset.mp hz⟩
  exact fun σ τ he => h σ τ fun x hx => he _ (hfin.mem_toFinset.mpr ⟨x, hx, rfl⟩)

/-- The physical distance between two sites in the sampling convention. -/
theorem site_distance (ha : 0 < a) (x y : Site) :
    dist (latticePoint a x) (latticePoint a y) = a * (latticeRadius (x - y) : ℝ) := by
  have he : latticePoint a x - latticePoint a y = a • latticePoint 1 (x - y) := by
    ext i
    simp [latticePoint, mul_sub]
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_pos ha, latticeRadius_cast]
  rfl

/-- Radius r in the physical window fits inside the lattice radius
floor(2r/a), even with two independent rounding errors. -/
theorem Reads.inside (h : Reads P (Metric.closedBall c r) F)
    (ha : 0 < a) (hr : 2 * a ≤ r) (ho : dist (latticePoint a o) c ≤ a) :
    ∃ S : Finset Site, SpinLocal S F ∧ ∀ z ∈ S, latticeRadius (z - o) ≤ ⌊(2 * r) / a⌋₊ := by
  have hb (x) (hx : x ∈ Metric.closedBall c r) : ‖x‖ ≤ r + ‖c‖ := by
    have hxc := Metric.mem_closedBall.mp hx
    rw [dist_eq_norm] at hxc
    exact (norm_le_norm_sub_add x c).trans (add_le_add_left hxc _)
  obtain ⟨S, hs, hz⟩ := h.finite ha hb
  refine ⟨S, hs, ?_⟩
  intro z hS
  obtain ⟨x, hx, rfl⟩ := hz z hS
  apply Nat.le_floor
  rw [le_div_iff₀' ha, ← site_distance ha]
  have hp := dist_triangle (latticePoint a (P.site x)) x (latticePoint a o)
  rw [dist_eq_norm (latticePoint a (P.site x)) x] at hp
  have ht := dist_triangle x c (latticePoint a o)
  rw [dist_comm c] at ht
  linarith only [hp, ht, ho, hr, P.close x, Metric.mem_closedBall.mp hx]

/-- An exterior reading has no spin inside the concentric ball at half
the physical separation R. -/
theorem Reads.outside (h : Reads P A F) (ha : 0 < a) (hr : 4 * a ≤ R)
    (ho : dist (latticePoint a o) c ≤ a) (hb : ∀ x ∈ A, ‖x‖ ≤ L)
    (hc : ∀ x ∈ A, R ≤ dist x c) :
    ∃ T : Finset Site, SpinLocal T F ∧ ∀ z ∈ T, ⌊(R / 2) / a⌋₊ ≤ latticeRadius (z - o) := by
  obtain ⟨T, ht, hz⟩ := h.finite ha hb
  refine ⟨T, ht, ?_⟩
  intro z hT
  obtain ⟨x, hx, rfl⟩ := hz z hT
  have hR : 0 < R := by linarith
  rw [← Nat.cast_le (α := ℝ)]
  apply (Nat.floor_le (by positivity : 0 ≤ (R / 2) / a)).trans
  rw [div_le_iff₀' ha, ← site_distance ha]
  have hp := dist_triangle x (latticePoint a (P.site x)) c
  rw [dist_comm x (latticePoint a (P.site x)), dist_eq_norm (latticePoint a (P.site x)) x] at hp
  have ht' := dist_triangle (latticePoint a (P.site x)) (latticePoint a o) c
  linarith only [hp, ht', ho, hr, P.close x, hc x hx]

end UniqueCFT.Observation
end
