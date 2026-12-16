module

public import UniqueCFT.Conformal.Probe.Even
public import UniqueCFT.Conformal.Probe.Interpolation.Regular
public import UniqueCFT.Lattice.Collision.Modulus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exterior observation may meet cells crossing the boundary.
For every positive physical depth only the lattice sites beyond that
depth have to be present and unobserved. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory QFTInfra.Foundation Metric Set Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Observation.Collision Overlap Lattice.Collision

variable {B : Type*} [NormedAddCommGroup B] {D : Finset Site}
    {R l P r : ℝ} {V : Set (Point 2)} {a : ↥D → B}

/-- Presence and silence strictly inside the image of the patch. -/
def Quiet (V : Set (Point 2)) (r R : ℝ) (a : ↥D → B) : Prop :=
  (∀ i : Site, latticePoint R⁻¹ i ∈ buffer V r → i ∈ D) ∧
    ∀ i : ↥D, latticePoint R⁻¹ i.val ∈ buffer V r → a i = 0

private theorem close_site (hl : 0 < l) (hP : 32 ≤ P) (hR : 8 ≤ l * R)
    {x : Point 2} {i : Site} (hi : (latticeRadius (i - evenSite R x) : ℝ) ≤ 2 * (l * R) / P) :
    dist (latticePoint R⁻¹ i) x ≤ l / 4 := by
  have hr := pos_of_mul_pos_right ((show (0 : ℝ) < 8 by norm_num).trans_le hR) hl.le
  have hp : 0 < P := by linarith
  have hu : 2 * (l * R) / P ≤ l * R / 8 := by
    rw [div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left hP (mul_nonneg hl.le hr.le)]
  rw [dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (latticePoint R⁻¹ (evenSite R x)) _).trans
    ((add_le_add le_rfl (evenSite_close hr x)).trans ?_)
  rw [physical_lattice_distance hr, ← one_div R, ← add_div, div_le_iff₀ hr]
  linarith [hi.trans hu]

theorem Quiet.spatial_buffer (hq : Quiet V (l / 4) R a)
    (hl : 0 < l) (hP : 32 ≤ P) (hR : 8 ≤ l * R)
    {v : Point 2 → ℝ} (hv : ∀ x, v x ≠ 0 → closedBall x (l / 2) ⊆ V) :
    Buffer a (evenSite R) v l R P := by
  have hin (x) (hx : v x ≠ 0) (i : Site)
      (hi : (latticeRadius (i - evenSite R x) : ℝ) ≤ 2 * (l * R) / P) :
      latticePoint R⁻¹ i ∈ buffer V (l / 4) :=
    buffer_anti _ (show l / 4 ≤ l / 2 - l / 4 by linarith)
      (shift_buffer (buffer_of_ball (ball_subset_closedBall.trans (hv _ hx)))
        (close_site hl hP hR hi))
  exact ⟨fun x hx i hi => hq.1 _ (hin x hx i hi), fun x hx i hi => hq.2 _ (hin x hx _ hi)⟩

theorem Patch.spatial_buffer {U W : Set (Point 2)} {f g : Point 2 → Point 2}
    {A G : Point 2 → Point 2 →L[ℝ] Point 2} {H t : ℝ}
    (h : Patch W U f g A G H) (hl : 0 < l) (hP : 32 ≤ P) (hR : 8 ≤ l * R)
    (hq : Quiet (f '' U) (l / 4) R a)
    (hs : ∀ x ∈ U, g x ≠ f x → closedBall x l ⊆ U)
    (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 3) :
    Buffer a (evenSite R) (fun x => velocity U f g t x i) l R P := by
  refine hq.spatial_buffer hl hP hR (fun x hx => ?_)
  exact h.inner.velocity_buffer h.edge h.small ht hl.le hs
    (fun he => hx (congrFun he i))

private theorem safe_interior {n : ℕ} (hr : 0 < r) :
    safe V n r ⊆ Lattice.Collision.interior (buffer V (r / 2)) n (r / 2) := by
  intro x hx
  refine ⟨fun i j hji => (half_le_self hr.le).trans (hx.1 i j hji), ?_⟩
  intro i hi y hy
  by_contra! hn
  exact hy (buffer_anti _ (show r / 2 ≤ r - r / 2 by linarith)
    (shift_buffer (hx.2 i hi) ((dist_comm y (x i)).trans_le hn.le)))

variable [InnerProductSpace ℝ B]

theorem kernel_local (ν : CriticalState) (a : ↥D → B) (R : ℝ) (n : ℕ) (b : B) :
    LocallyIntegrable (kernel (exteriorPrior a) (field ν D R) n b) (locations volume n) := by
  have hm : Measurable (kernel (exteriorPrior a) (field ν D R) n b) := by
    have := measurable_field ν D R
    unfold kernel weightedMoment
    fun_prop
  refine (locallyIntegrable_const (unit ν R ^ n)).mono hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos (unit_pos _ _) _)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ σ, exteriorPrior a b σ * unit ν R ^ n := Finset.sum_le_sum fun σ _ => by
      rw [Pi.one_apply, mul_one, abs_mul, abs_of_nonneg (exteriorPrior_nonneg a b σ),
        Finset.abs_prod]
      refine mul_le_mul_of_nonneg_left ?_ (exteriorPrior_nonneg a b σ)
      simpa using Finset.prod_le_prod₀ (s := Finset.univ)
        (fun i _ => abs_nonneg (field ν D R σ (x i))) (fun i _ => field_le ν D R σ (x i))
    _ = unit ν R ^ n := by rw [← Finset.sum_mul, exteriorPrior_sum, one_mul]

variable {ι : Type*} {l' : Filter ι}
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
    {S : ι → Finset Site} {v : ∀ i, ↥(S i) → Y i} {M : ι → ℝ}

theorem eventual_modulus (ν : CriticalState) (hM : Tendsto M l' atTop)
    (hq : ∀ τ : ℝ, 0 < τ → ∀ᶠ i in l', Quiet V τ (M i) (v i))
    (n : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l', ∀ y,
      KernelModulus V r C (2 / M i)
        (kernel (exteriorPrior (v i)) (field ν (S i) (M i)) n y) := by
  obtain ⟨C, R₀, hC, _, hm⟩ := modulus_exists ν n (half_pos hr)
  refine ⟨C, hC.le, ?_⟩
  filter_upwards [hM.eventually (eventually_ge_atTop R₀), hq _ (half_pos hr)] with i hi hqi
  intro y
  obtain ⟨hb, hc⟩ := hm _ _ _ _ hi (LocalLaw.exterior y hqi.1 hqi.2)
  exact ⟨hC.le, fun x hx => hb x (safe_interior hr hx),
    fun x hx z hz => hc x (safe_interior hr hx) z (safe_interior hr hz)⟩

end UniqueCFT.Probe
end
