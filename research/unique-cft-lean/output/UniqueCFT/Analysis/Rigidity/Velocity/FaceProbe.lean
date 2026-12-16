module

public import UniqueCFT.Analysis.Rigidity.Velocity.FaceOutside
public import Mathlib.Topology.Sets.VietorisTopology

/-! The negative tests of a compact family persist under small
perturbations. The tolerance for the distance of each test to the
normal space may be chosen after finding its negative margin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Face

open Set Metric TopologicalSpace Filter
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ε η δ : ℝ} {N : Submodule ℝ E} {w : E}

def Tests (S : Set E) (N : Submodule ℝ E) (δ η : ℝ) : Prop :=
  ∀ v ∈ sphere (0:E) 1 ∩ (N : Set E), ∃ g ∈ S,
    ‖g-N.starProjection g‖ < η ∧ ⟪g,v⟫ < -δ

def Outer (S : Set E) (N : Submodule ℝ E) (w : E) (δ ε : ℝ) : Prop :=
  ∀ g ∈ S, ‖g-N.starProjection g‖ < ε ∨ δ < ⟪g,w⟫

theorem exists_positive {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 (0:ℝ), P x) :
    ∃ x > (0:ℝ), P x := by
  have h' : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  exact (h'.and (h.filter_mono nhdsWithin_le_nhds)).exists

private theorem sphere_compact (N : Submodule ℝ E) :
    IsCompact (sphere (0:E) 1 ∩ (N : Set E)) :=
  (isCompact_sphere _ _).inter_right N.isClosed_of_finiteDimensional

theorem negative_margin (S : Set E) :
    ∃ δ > (0:ℝ), ∀ v ∈ sphere (0:E) 1 ∩ (normal S : Set E),
      ∃ g ∈ S, g ∈ normal S ∧ ⟪g,v⟫ < -δ := by
  apply exists_positive
  refine (sphere_compact _).eventually_forall_of_forall_eventually (fun v hv => ?_)
  have he : v ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hv.1).trans_ne one_ne_zero)
  obtain ⟨g,hg,hm,ht⟩ := negative hv.2 he
  have hh : ∀ᶠ z : ℝ × E in 𝓝 (0,v), ⟪g,z.2⟫ < -z.1 :=
    (isOpen_lt (continuous_const.inner continuous_snd) continuous_fst.neg).mem_nhds
      (by change ⟪g,v⟫ < -(0:ℝ); rwa [neg_zero])
  exact hh.mono fun _ h => ⟨g,hg,hm,h⟩

private theorem open_probe (N : Submodule ℝ E) (η δ : ℝ) :
    IsOpen {z : E × E | ‖z.1-N.starProjection z.1‖ < η ∧ ⟪z.1,z.2⟫ < -δ} := by
  rw [Set.ofPred_and]
  refine (isOpen_lt (continuous_fst.sub (N.starProjection.continuous.comp continuous_fst)).norm
    continuous_const).inter (isOpen_lt (continuous_fst.inner continuous_snd) continuous_const)

theorem probes (S : Compacts E) :
    ∃ δ > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ T : Compacts E in 𝓝 S, Tests (T : Set E) (normal S) δ η := by
  obtain ⟨δ,hδ,hv⟩ := negative_margin (S : Set E)
  refine ⟨δ,hδ,fun η hη => ?_⟩
  unfold Tests
  refine (sphere_compact _).eventually_forall_of_forall_eventually (fun v hs => ?_)
  obtain ⟨g,hg,hm,ht⟩ := hv v hs
  obtain ⟨U,V,hu,hgu,hv,hvv,h⟩ := mem_nhds_prod_iff'.mp
    ((open_probe (normal S) η δ).mem_nhds (x := (g,v))
      ⟨by rw [Submodule.starProjection_eq_self_iff.mpr hm,sub_self,norm_zero]; exact hη,ht⟩)
  have ht' := (Compacts.isOpen_inter_nonempty_of_isOpen hu).mem_nhds
    (x := S) ⟨g,hg,hgu⟩
  filter_upwards [prod_mem_nhds ht' (hv.mem_nhds hvv)] with z hz
  obtain ⟨y,hy,hyu⟩ := hz.1
  exact ⟨y,hy,h (a := (y,z.2)) ⟨hyu,hz.2⟩⟩

private theorem outer_near_aux (S : Compacts E) (N : Submodule ℝ E) (w : E)
    (hg : Outer S N w 0 ε) :
    ∃ δ > (0:ℝ), ∀ᶠ T : Compacts E in 𝓝 S, Outer (T : Set E) N w δ ε := by
  have hh : ∀ᶠ δ in 𝓝 (0:ℝ), Outer S N w δ ε := by
    unfold Outer
    refine S.isCompact.eventually_forall_of_forall_eventually (fun g hs => ?_)
    have ho : IsOpen {p : ℝ × E | ‖p.2-N.starProjection p.2‖ < ε ∨ p.1 < ⟪p.2,w⟫} := by
      rw [Set.ofPred_or]
      refine IsOpen.union ?_ ?_
      · exact isOpen_lt (continuous_snd.sub
          (N.starProjection.continuous.comp continuous_snd)).norm continuous_const
      exact isOpen_lt continuous_fst (continuous_snd.inner continuous_const)
    exact ho.mem_nhds (x := (0,g)) (hg g hs)
  obtain ⟨δ,hd,hout⟩ := exists_positive hh
  refine ⟨δ,hd,?_⟩
  let U := {g : E | ‖g-N.starProjection g‖ < ε ∨ δ < ⟪g,w⟫}
  have hu : IsOpen U := by
    unfold U
    rw [Set.ofPred_or]
    exact (isOpen_lt (continuous_id'.sub N.starProjection.continuous).norm
      continuous_const).union (isOpen_lt continuous_const (continuous_id'.inner continuous_const))
  exact (Compacts.isOpen_subsets_of_isOpen hu).mem_nhds hout

theorem outer_near (S : Compacts E) (hε : 0 < ε) :
    ∃ w ∈ (normal S)ᗮ, ‖w‖ ≤ 1 ∧
      ∃ δ > (0:ℝ), ∀ᶠ T : Compacts E in 𝓝 S, Outer (T : Set E) (normal S) w δ ε := by
  obtain ⟨w,hw,he,hg⟩ := transverse S.isCompact hε
  exact ⟨w,hw,he,outer_near_aux S _ _ hg⟩

end UniqueCFT.Rigidity.Velocity.Face
end
