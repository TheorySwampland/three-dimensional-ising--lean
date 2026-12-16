module

public import UniqueCFT.Lattice.Curve.Split

/-! Splitting two distant contacts without splitting their conditioning
regions. All identities are additive, including for infinite charges.
Only the two cross terms require absolute mutual information. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {B U V A X Y : Set ℂ}

theorem Windows.merge (h : Windows B U V) (k : Windows A X Y)
    (hd : Disjoint (B ∪ U ∪ V) (A ∪ X ∪ Y)) :
    Windows (B ∪ A) (U ∪ X) (V ∪ Y) := by
  simp only [disjoint_union_left,disjoint_union_right] at hd
  obtain ⟨⟨⟨⟨_,hUA⟩,hVA⟩,⟨⟨hBX,_⟩,hVX⟩⟩,⟨⟨hBY,hUY⟩,_⟩⟩ := hd
  refine ⟨h.base.union k.base,h.left.union k.left,h.right.union k.right,
    h.base_bound.union k.base_bound,h.left_bound.union k.left_bound,
    h.right_bound.union k.right_bound,?_,?_,?_⟩
  · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨h.base_left,hBX⟩,
      disjoint_union_right.mpr ⟨hUA.symm,k.base_left⟩⟩
  · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨h.base_right,hBY⟩,
      disjoint_union_right.mpr ⟨hVA.symm,k.base_right⟩⟩
  exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨h.gap,hUY⟩,
    disjoint_union_right.mpr ⟨hVX.symm,k.gap⟩⟩

variable (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hc : CircleCover M 1)
include hΩ hm hc

private theorem cross_step (h : Windows B U V)
    (hf : FiniteInfo Ω (M (B ∪ U)) (M V)) :
    charge Ω M B U V + ENNReal.ofReal (mutualInfo Ω (M B) (M V)) =
      ENNReal.ofReal (mutualInfo Ω (M (B ∪ U)) (M V)) := by
  have hu := join_union hm hc h.base h.left h.base_bound h.left_bound
  have hd := hm.locality (disjoint_union_left.mpr ⟨h.base_right,h.gap⟩)
  have hf' := hf.swap hΩ hd
  rw [mutual_swap hΩ (hm.locality h.base_right),mutual_swap hΩ hd]
  rw [hu] at hf' hd ⊢
  rw [charge,hf'.charge_eq hΩ (hm.matrix B h.base h.base_bound)
    (hm.matrix V h.right h.right_bound) (hm.matrix U h.left h.left_bound)
    (hm.locality h.base_left) hd,change,← ENNReal.ofReal_add
      (sub_nonneg.mpr (hf'.mutual_mono hΩ (le_join_left _ _))) (mutual_nonneg hΩ _ _),
    sub_add_cancel]

theorem cross_pair (hb : IsOpen B) (hu : IsOpen U) (ha : IsOpen A) (hx : IsOpen X)
    (hb' : Bornology.IsBounded B) (hu' : Bornology.IsBounded U)
    (ha' : Bornology.IsBounded A) (hx' : Bornology.IsBounded X)
    (hbu : Disjoint B U) (hax : Disjoint A X) (hd : Disjoint (B ∪ U) (A ∪ X))
    (hf : FiniteInfo Ω (M (B ∪ U)) (M (A ∪ X))) :
    charge Ω M B U A + charge Ω M A X (B ∪ U) +
      ENNReal.ofReal (mutualInfo Ω (M B) (M A)) =
      ENNReal.ofReal (mutualInfo Ω (M (B ∪ U)) (M (A ∪ X))) := by
  have h₁ := hd.mono_right subset_union_left
  have h : Windows B U A :=
    ⟨hb,hu,ha,hb',hu',ha',hbu,h₁.mono_left subset_union_left,h₁.mono_left subset_union_right⟩
  have k : Windows A X (B ∪ U) :=
    ⟨ha,hx,hb.union hu,ha',hx',hb'.union hu',hax,h₁.symm,
      hd.symm.mono_left subset_union_right⟩
  rw [add_comm (charge _ _ B U A),add_assoc,
    cross_step hΩ hm hc h (hf.mono hΩ le_rfl (hm.isotone subset_union_left)),
    mutual_swap hΩ (hm.locality h₁),cross_step hΩ hm hc k (hf.swap hΩ (hm.locality hd)),
    mutual_swap hΩ (hm.locality hd.symm)]

variable [TopologicalSpace.SeparableSpace H]

theorem charge_shift (h : Windows B U V)
    (ha : IsOpen A) (hx : IsOpen X) (ha' : Bornology.IsBounded A)
    (hx' : Bornology.IsBounded X) (hax : Disjoint A X)
    (hd : Disjoint (B ∪ U ∪ V) (A ∪ X)) :
    charge Ω M (B ∪ A) (U ∪ X) V + charge Ω M B V A =
      charge Ω M B U V + charge Ω M (B ∪ U) V (A ∪ X) := by
  obtain ⟨hbu,hv⟩ := disjoint_union_left.mp hd
  obtain ⟨hb,hu⟩ := disjoint_union_left.mp hbu
  have hw : Windows B V (U ∪ (A ∪ X)) :=
    ⟨h.base,h.right,h.left.union (ha.union hx),h.base_bound,h.right_bound,
      h.left_bound.union (ha'.union hx'),h.base_right,
      disjoint_union_right.mpr ⟨h.base_left,hb⟩,disjoint_union_right.mpr ⟨h.gap.symm,hv⟩⟩
  have h₁ := charge_chain hΩ hm hc hw h.left subset_union_left (ha.union hx)
    subset_union_right hu (join_union hm hc h.left (ha.union hx) h.left_bound (ha'.union hx'))
  rw [union_left_comm] at hw h₁
  have hd' := disjoint_union_right.mpr ⟨(hu.mono_right subset_union_left).symm,hax⟩
  have h₂ := charge_chain hΩ hm hc hw ha subset_union_left (h.left.union hx)
    subset_union_right hd' (join_union hm hc ha (h.left.union hx) ha' (h.left_bound.union hx'))
  have hr := hw.follow ha subset_union_left (h.left.union hx) subset_union_right hd'
  rw [← charge_symm hΩ hm hr,add_comm,← h₂,h₁,charge_symm hΩ hm h]

theorem charge_bridges (h : Windows B U V) (k : Windows A X Y)
    (hd : Disjoint (B ∪ U ∪ V) (A ∪ X ∪ Y)) :
    charge Ω M (B ∪ A) (U ∪ X) (V ∪ Y) +
        (charge Ω M B V A + charge Ω M A Y (B ∪ V)) =
      charge Ω M B U V + charge Ω M A X Y +
        (charge Ω M (B ∪ U) V (A ∪ X) + charge Ω M (A ∪ X) Y (B ∪ U ∪ V)) := by
  have hj := h.merge k hd
  have he := charge_chain hΩ hm hc hj h.right subset_union_left k.right subset_union_right
    (hd.mono subset_union_right subset_union_right)
    (join_union hm hc h.right k.right h.right_bound k.right_bound)
  have h₁ := charge_shift hΩ hm hc h k.base k.left k.base_bound k.left_bound k.base_left
    (hd.mono_right subset_union_left)
  have ht : B ∪ V ∪ U = B ∪ U ∪ V := union_right_comm _ _ _
  have h₂ := charge_shift hΩ hm hc k (h.base.union h.right) h.left
    (h.base_bound.union h.right_bound) h.left_bound
    (disjoint_union_left.mpr ⟨h.base_left,h.gap.symm⟩) (ht.symm ▸ hd.symm)
  rw [ht,union_comm X U,← union_assoc,union_comm A B] at h₂
  rw [he,add_add_add_comm,h₁,h₂,add_add_add_comm]

end UniqueCFT.Entropy.Sweep.Curve
end
