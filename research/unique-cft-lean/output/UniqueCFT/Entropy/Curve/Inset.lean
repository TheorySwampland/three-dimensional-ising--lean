module

public import UniqueCFT.Entropy.Curve.Pair
public import UniqueCFT.Entropy.Contact.Covariance
import Mathlib.Tactic.Linarith

/-! When a closed conditioning window contracts into its interior,
a single scale and translation put a nearby outer trial back into the
original window. A probe separated from the condition can pay for
the same motion with any prescribed enlargement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Geometry.Wedge Metric Set Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : ℕ → ℝ} {S : Finset Site → ℝ}
    {B U V Y : Set ℂ} {c : ℂ} {k : ℝ}

def Inset (B : Set ℂ) (c : ℂ) : Prop :=
  ∀ᶠ s : ℝ in 𝓝[<] 1, ∀ z ∈ closure B, s • z - (s-1) • c ∈ B

theorem Inset.disk {r : ℝ} (hr : 0 < r) : Inset (ball c r) c := by
  filter_upwards [show ∀ᶠ s : ℝ in 𝓝[<] 1, s < 1 from self_mem_nhdsWithin,
    (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with s hs hp z hz
  rw [mem_ball,dist_eq_norm,sub_smul,one_smul,sub_sub,sub_add_cancel,← smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos hp,← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left (mem_closedBall.mp (closure_ball_subset_closedBall hz))
    hp.le).trans_lt (mul_lt_of_lt_one_left hr hs)

theorem contract_inside (c : ℂ) (hu : Bornology.IsBounded U)
    (hv : IsOpen V) (hi : closure U ⊆ V) :
    ∀ᶠ s : ℝ in 𝓝[<] 1, ∀ z ∈ closure U, s • z - (s-1) • c ∈ V := by
  have h : Continuous (fun p : ℝ × ℂ => p.1 • p.2 - (p.1-1) • c) := by fun_prop
  obtain ⟨A,D,ho,_,ha,hd,he⟩ := generalized_tube_lemma (isCompact_singleton (x := (1:ℝ)))
    hu.isCompact_closure (hv.preimage h) (by
      rintro ⟨s,z⟩ ⟨hs,hz⟩
      change s = 1 at hs
      subst s
      simpa using hi hz)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (ha (mem_singleton _)))] with s hs z hz
  exact he (show (s,z) ∈ A ×ˢ D from ⟨hs,hd hz⟩)

theorem bounded_scale (hk : 0 < k) (hb : Bornology.IsBounded B) :
    Bornology.IsBounded ((fun z => k • z) ⁻¹' B) := by
  obtain ⟨R,hR⟩ := hb.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨R/k,fun z hz => ?_⟩
  have he := hR (k • z) hz
  rwa [norm_smul,Real.norm_eq_abs,abs_of_pos hk,mul_comm,← le_div_iff₀ hk] at he

private theorem shift_isometry (d : ℂ) : Isometry (fun z : ℂ => z - d) := by
  apply Isometry.of_dist_eq
  intro z w
  exact dist_sub_right _ _ _

theorem planar_contract (hr : PlanarRigid Ω M) (hs : PlanarMap Ω M M (fun z => k • z))
    (c : ℂ) : PlanarMap Ω M M (fun z => k • z - (k-1) • c) := by
  let d := (k-1) • c
  let g := fun z : ℂ => z - d
  have hg : PlanarMap Ω M M g := by
    simpa only [rotation_apply,Circle.coe_one,one_mul] using hr 1 d
  obtain ⟨u,hu,hm⟩ := hs
  obtain ⟨v,hv,hn⟩ := hg
  refine ⟨u*v,by change u (v Ω) = Ω; rw [hv,hu],?_⟩
  intro E ho hb
  have hx : IsOpen (g ⁻¹' E) := ho.preimage (continuous_id.sub continuous_const)
  have hy : Bornology.IsBounded (g ⁻¹' E) :=
    (shift_isometry d).antilipschitzWith.isBounded_preimage hb
  change M ((fun z => k • z) ⁻¹' (g ⁻¹' E)) = _
  rw [hm _ hx hy, hn _ ho hb, conjugate_mul]

/-- The smaller comparison window may include an internal seam.
The field algebra used on it is the same as on its open filling. -/
def UpperAt (S : Finset Site → ℝ) (N : ℕ → ℝ) (Ω : H)
    (M : Set ℂ → VonNeumannAlgebra H) (B : Set ℂ) : Prop :=
  ∀ ⦃X Y : Set ℂ⦄, Window X → IsOpen Y → Bornology.IsBounded Y →
    closure X ⊆ Y → Disjoint (closure Y) (closure B) →
    ∀ y > mutualInfo Ω (M Y) (M B), ∀ᶠ n in atTop, pairMean S (N n) X B < y

theorem PairTransfer.upper_at (h : PairTransfer S N Ω M) (hΩ : ‖Ω‖ = 1)
    (hr : PlanarRigid Ω M) (hs : ∀ s : ℝ, 0 < s → PlanarMap Ω M M (fun z => s • z))
    (hb : Window B) (ho : IsOpen V) (hv : Bornology.IsBounded V)
    (he : closure V = closure B) (ha : M V = M B) (hi : Inset V c) :
    UpperAt S N Ω M B := by
  intro X Y hx hy hy' hxy hd y hz
  obtain ⟨s,hp,hs',hi'⟩ := ((show ∀ᶠ s : ℝ in 𝓝[<] 1, 0 < s from
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
    ((contract_inside c hx.bounded hy hxy).and hi)).exists
  let g := fun z : ℂ => s • z - (s-1) • c
  have hg : Continuous g := by unfold g; fun_prop
  have hg' {E : Set ℂ} (hE : Bornology.IsBounded E) : Bornology.IsBounded (g ⁻¹' E) :=
    bounded_scale (B := (fun z : ℂ => z - (s-1) • c) ⁻¹' E) hp ((shift_isometry ((s-1) • c)).antilipschitzWith.isBounded_preimage hE)
  rw [he] at hi'
  refine h.upper hx hb (hy.preimage hg) (hg' hy') (ho.preimage hg) (hg' hv) hs' hi' ?_ y ?_
  · rw [← he] at hd
    exact (hd.preimage g).mono (hg.closure_preimage_subset Y) (hg.closure_preimage_subset V)
  obtain ⟨u,hu,hm⟩ := planar_contract hr (hs s hp) c
  change mutualInfo Ω (M (g ⁻¹' Y)) (M (g ⁻¹' V)) < y
  rw [show M (g ⁻¹' Y) = _ from hm _ hy hy',show M (g ⁻¹' V) = _ from hm _ ho hv,ha]
  simpa only [hu] using
    (mutualInfo_conjugate u hΩ (M Y) (M B)).trans_lt hz

end UniqueCFT.Entropy.Sweep.Curve
end
