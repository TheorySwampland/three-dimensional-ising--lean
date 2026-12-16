module

public import UniqueCFT.Lattice.ContactTransfer.Limit
public import UniqueCFT.Lattice.Strip.Window.GermReadMargin
public import UniqueCFT.Entropy.Contact.Radius

/-! A compact interior test is eventually contained in the sampled
lattice window. The window may move with the mesh, for example when
its disk radius converges without a prescribed speed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep StripWindow QFTModel.Ising3D Filter Metric Set
open scoped Topology

variable {a N s : ℕ → ℝ} {r : ℝ} {ω : Circle × ℂ}
    {S : ℕ → Finset PlaneSite} {A B : Set ℂ} {F : ℝ → Set ℂ}

/-- Uniform containment of each compactly supported inner test in the
physical coordinates of the undisplaced lattice. -/
def ContainsInterior (a : ℕ → ℝ) (S : ℕ → Finset PlaneSite) (θ : Circle) (A : Set ℂ) : Prop :=
  ∀ K : Set ℂ, closure K ⊆ A → Germ.Contains a S (rotation θ ⁻¹' K)

theorem mem_magnify_iff {z : ℂ} {t : ℝ} (ht : 0 < t) :
    z ∈ magnify t A ↔ t⁻¹ • z ∈ A := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [inv_smul_smul₀ ht.ne']
  · intro h
    exact ⟨_,h,smul_inv_smul₀ ht.ne' _⟩

theorem mem_disk_iff {z : ℂ} {t : ℝ} (ht : 0 < t) :
    z ∈ ball 0 (t*r) ↔ t⁻¹ • z ∈ ball 0 r := by
  rw [mem_ball, mem_ball, dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ht), inv_mul_lt_iff₀ ht]

theorem containsInterior (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)
    (hω : ω.2 ∈ cell) (hs : Tendsto s atTop (𝓝 r))
    (ho : IsOpen {p : ℝ × ℂ | p.2 ∈ F p.1}) (hb : Bornology.IsBounded (F r))
    (hm : ∀ᶠ n in atTop, ∀ i, (N n)⁻¹ • position ω i ∈ F (s n) → i ∈ S n) :
    ContainsInterior a S ω.1 (F r) := by
  intro K hk
  have hc := (hb.subset (subset_closure.trans hk)).isCompact_closure
  obtain ⟨U,V,hu,hv,hr,hi,he⟩ := generalized_tube_lemma (isCompact_singleton (x := r))
    hc ho (by
      rintro ⟨t,z⟩ ⟨ht,hz⟩
      change t = r at ht
      subst t
      exact hk hz)
  obtain ⟨δ,hd,hh⟩ := hc.exists_thickening_subset_open hv hi
  have ht := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hN
  filter_upwards [hs.eventually (hu.mem_nhds (hr (mem_singleton _))),hm,ha,
    hN.eventually (eventually_gt_atTop 0),ht.eventually_lt_const hd] with n hn hm ha hp hδ
  intro i h
  rw [mem_preimage,Germ.planarPoint_eq,ha] at h
  apply hm i
  apply he (a := (s n,(N n)⁻¹ • position ω i))
  refine ⟨hn,hh (mem_thickening_iff.mpr ⟨_,subset_closure h,?_⟩)⟩
  exact (Panels.displacement hω hp i).trans_lt hδ

theorem within_of_margin (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)
    (hω : ω.2 ∈ cell) (ho : IsOpen B) (hb : Bornology.IsBounded A) (hi : closure A ⊆ B)
    (hm : ∀ᶠ n in atTop, ∀ i ∈ S n, (N n)⁻¹ • position ω i ∈ A) :
    Germ.Within a S (rotation ω.1 ⁻¹' B) := by
  obtain ⟨δ,hd,hh⟩ := hb.isCompact_closure.exists_thickening_subset_open ho hi
  have ht := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hN
  filter_upwards [hm,ha,hN.eventually (eventually_gt_atTop 0),ht.eventually_lt_const hd]
    with n hm ha hp hδ
  intro i h
  rw [mem_preimage,Germ.planarPoint_eq,ha]
  apply hh
  apply mem_thickening_iff.mpr
  exact ⟨_,subset_closure (hm i h),by rw [dist_comm]; exact (Panels.displacement hω hp i).trans_lt hδ⟩

theorem isOpen_movingBall : IsOpen {p : ℝ × ℂ | p.2 ∈ ball (0:ℂ) p.1} :=
  isOpen_lt (continuous_snd.dist continuous_const) continuous_fst

end UniqueCFT.ContactTransfer
end
