module

public import UniqueCFT.Field.Spectrum.Multiplier
public import UniqueCFT.Conformal.Spectrum.Heat
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Strict spectral cutoffs for the original unitary time evolution.
The closed span uses the physical energy 2πp in the Fourier convention of
the GNS packets. Taking the difference between successive strict cutoffs
retains any atom at the lower endpoint of each interval. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Band

open UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Set
open scoped Real InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {n : ℕ} {x : E} {f g : TestLine}

/-- Angular frequency of a Fourier test. -/
def angular (p : ℝ) := 2 * π * p

theorem angular_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ angular p :=
  mul_nonneg Real.two_pi_pos.le hp

/-- Only positive frequencies matter. At the upper endpoint the test vanishes. -/
def Below (n : ℕ) (f : TestLine) : Prop :=
  HasCompactSupport (f : ℝ → ℂ) ∧ ∀ p : ℝ, 0 ≤ p → f p ≠ 0 → angular p < n

def source (U : OneParameterUnitaryGroup E) (n : ℕ) : Set E :=
  {y | ∃ (f : TestLine) (x : E), Below n f ∧ packet U f x = y}

def low (U : OneParameterUnitaryGroup E) (n : ℕ) : Submodule ℂ E :=
  (Submodule.span ℂ (source U n)).topologicalClosure

theorem closed_low (U : OneParameterUnitaryGroup E) (n : ℕ) :
    IsClosed (low U n : Set E) := Submodule.isClosed_topologicalClosure _

instance (U : OneParameterUnitaryGroup E) (n : ℕ) : CompleteSpace (low U n) :=
  @IsClosed.completeSpace_coe _ _ _ _ (closed_low U n)

theorem mem_low (U : OneParameterUnitaryGroup E) (hf : Below n f) (y : E) :
    packet U f y ∈ low U n :=
  (Submodule.span ℂ (source U n)).le_topologicalClosure
    (Submodule.subset_span ⟨f, y, hf, rfl⟩)

theorem low_le {M : Submodule ℂ E} (hM : IsClosed (M : Set E))
    (h : ∀ f : TestLine, Below n f → ∀ y, packet U f y ∈ M) : low U n ≤ M := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hM
  rintro _ ⟨f, y, hf, rfl⟩
  exact h f hf y

theorem low_mono (U : OneParameterUnitaryGroup E) : Monotone (low U) := by
  intro i j hij
  apply low_le (closed_low U j)
  intro f hf y
  exact mem_low U ⟨hf.1, fun p hp hn =>
    (hf.2 p hp hn).trans_le (Nat.cast_le.mpr hij)⟩ y

theorem low_zero (hU : PositiveSpectrum U) : low U 0 = ⊥ := by
  apply le_bot_iff.mp
  apply low_le (by simp)
  intro f hf y
  have he : packet U f = 0 := hU f fun p hp => by
    by_contra hne
    have hl := hf.2 p hp hne
    rw [Nat.cast_zero] at hl
    exact hl.not_ge (angular_nonneg hp)
  simp [he]

/-- The range for energies in the half-open interval [n,n+1). -/
def space (U : OneParameterUnitaryGroup E) (n : ℕ) : Submodule ℂ E :=
  low U (n+1) ⊓ (low U n)ᗮ

theorem closed_space (U : OneParameterUnitaryGroup E) (n : ℕ) :
    IsClosed (space U n : Set E) :=
  (closed_low U (n+1)).inter (Submodule.isClosed_orthogonal _)

instance (U : OneParameterUnitaryGroup E) (n : ℕ) : CompleteSpace (space U n) :=
  @IsClosed.completeSpace_coe _ _ _ _ (closed_space U n)

def proj (U : OneParameterUnitaryGroup E) (n : ℕ) : E →L[ℂ] E :=
  (space U n).starProjection

theorem proj_mem (U : OneParameterUnitaryGroup E) (n : ℕ) (x : E) :
    proj U n x ∈ space U n := (space U n).starProjection_apply_mem x

theorem proj_eq_self (hx : x ∈ space U n) : proj U n x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

theorem norm_proj (U : OneParameterUnitaryGroup E) (n : ℕ) (x : E) :
    ‖proj U n x‖ ≤ ‖x‖ := (space U n).norm_starProjection_apply_le x

theorem proj_inner (U : OneParameterUnitaryGroup E) (n : ℕ) (x y : E) :
    ⟪proj U n x,y⟫_ℂ = ⟪x,proj U n y⟫_ℂ :=
  Submodule.inner_starProjection_left_eq_right _ _ _

theorem ortho_lt {m : ℕ} (hmn : m < n) {y : E} (hx : x ∈ space U m)
    (hy : y ∈ space U n) : ⟪x,y⟫_ℂ = 0 :=
  (Submodule.mem_orthogonal _ _).mp hy.2 x (low_mono U hmn hx.1)

theorem ortho {m : ℕ} (hmn : m ≠ n) {y : E} (hx : x ∈ space U m)
    (hy : y ∈ space U n) : ⟪x,y⟫_ℂ = 0 := by
  rcases lt_or_gt_of_ne hmn with h | h
  · exact ortho_lt h hx hy
  rw [← inner_conj_symm, ortho_lt h hy hx, map_zero]

theorem low_ext {A B : E →L[ℂ] E}
    (h : ∀ f : TestLine, Below n f → ∀ y, A (packet U f y) = B (packet U f y))
    (hx : x ∈ low U n) : A x = B x := by
  have hs : low U n ≤ (A-B).ker := by
    apply low_le (A-B).isClosed_ker
    intro f hf y
    change A (packet U f y) - B (packet U f y) = 0
    exact sub_eq_zero.mpr (h f hf y)
  exact sub_eq_zero.mp (hs hx)

theorem packet_eq_low (hU : PositiveSpectrum U) (hx : x ∈ low U n)
    (he : ∀ p : ℝ, 0 ≤ p → angular p < n → f p = g p) : packet U f x = packet U g x := by
  refine low_ext (n := n) (U := U) ?_ hx
  intro q hq y
  rw [← packet_product, ← packet_product]
  refine DFunLike.congr_fun (packet_congr hU ?_) y
  intro p hp
  simp only [multiplierProduct_apply]
  by_cases heq : q p = 0
  · simp [heq]
  rw [he p hp (hq.2 p hp heq)]

theorem packet_one_low (hU : PositiveSpectrum U) (hx : x ∈ low U n)
    (he : ∀ p : ℝ, 0 ≤ p → angular p < n → f p = 1) : packet U f x = x := by
  refine low_ext (B := ContinuousLinearMap.id ℂ E) (n := n) (U := U) ?_ hx
  intro q hq y
  rw [← packet_product, ContinuousLinearMap.id_apply]
  refine DFunLike.congr_fun (packet_congr hU ?_) y
  intro p hp
  rw [multiplierProduct_apply]
  by_cases heq : q p = 0
  · simp [heq]
  rw [he p hp (hq.2 p hp heq), one_mul]

theorem packet_zero_high (hx : x ∈ (low U n)ᗮ) (hf : Below n f) : packet U f x = 0 := by
  have hs : Below n (squareAmp f) := by
    refine ⟨?_, fun p hp hne => hf.2 p hp fun he => hne (by simp [squareAmp_apply, he])⟩
    exact hf.1.mul_left (f := fun p => star (f p))
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_packet_square]
  exact (Submodule.mem_orthogonal' _ _).mp hx _ (mem_low U hs x)

end StressTensor.IsingIII.RealTime.Band
end
