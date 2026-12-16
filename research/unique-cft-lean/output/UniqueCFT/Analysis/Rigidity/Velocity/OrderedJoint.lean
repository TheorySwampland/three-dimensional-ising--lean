module

public import UniqueCFT.Analysis.Rigidity.Velocity.AngularMix
public import UniqueCFT.Analysis.Rigidity.Velocity.OrderedAngles

/-! Compact convex feasible sets for simultaneous angular estimates,
including comparisons across different pairs of points. Restrictions
to any subfamily retain the same bounds and the same slopes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set
open scoped RealInnerProductSpace Classical

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C ε η : ℝ} {p V : ι → E}

def orderedJoint (F : E → ℝ) (C ε η : ℝ) (p : ι → E) : Set (ι → E) :=
  {V | Linked F C ε p V ∧ OrderedRates ε η p V}

theorem orderedJoint_restrict (h : V ∈ orderedJoint F C ε η p) (q : κ → ι) :
    V ∘ q ∈ orderedJoint F C ε η (p ∘ q) := by
  let s : κ × κ → ι × ι := fun a => (q a.1,q a.2)
  exact ⟨⟨fun i => h.1.vertex (q i),fun i j => h.1.pair (q i) (q j),
    fun a => h.1.bounds (s a),fun a => h.1.error (s a)⟩,fun a b => h.2 (s a) (s b)⟩

theorem orderedJoint_convex (F : E → ℝ) (C ε η : ℝ) (p : ι → E) :
    Convex ℝ (orderedJoint F C ε η p) := by
  intro V hV W hW a b ha hb hab
  refine ⟨hV.1.mix hW.1 ha hb hab,fun i j => ?_⟩
  rw [chord_mix,chord_mix,rate_mix hab,rate_mix hab]
  exact (hV.2 i j).mix (hW.2 i j) ha hb hab

private theorem comparable_closed {A : Type*} [TopologicalSpace A] {f g : A → ℝ}
    (hf : Continuous f) (hg : Continuous g) (ε η e d : ℝ) :
    IsClosed {x : A | comparable ε η e d (f x) (g x)} := by
  simp only [comparable,Set.ofPred_forall,Set.ofPred_and]
  refine isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact (isClosed_le hg (hf.add continuous_const)).inter
    ((isClosed_le ((hf.sub hg).mul continuous_const) continuous_const).inter
      (isClosed_iInter fun _ => isClosed_le hf (hg.add continuous_const)))

theorem linked_compact [FiniteDimensional ℝ E]
    (F : E → ℝ) (C ε : ℝ) (p : ι → E) :
    IsCompact {V | Linked F C ε p V} := by
  let L := fun a (V : ι → E) => rate (chord p a) (chord V a)
  have hc (a) : Continuous (L a) := (rate_continuous _).comp (chord_continuous a)
  let A := ⋂ a, {V : ι → E | L a V ∈ Icc (1:ℝ) C}
  let B := ⋂ a, {V : ι → E | ‖chord V a - L a V • chord p a‖ ≤ ε * ‖chord p a‖}
  have he : {V | Linked F C ε p V} = joint C (body F C) p ∩ (A ∩ B) := by
    ext V
    simp only [joint,mem_ofPred_eq,mem_inter_iff,A,B,mem_iInter]
    exact ⟨fun h => ⟨⟨h.vertex,h.pair⟩,h.bounds,h.error⟩,
      fun h => ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩⟩
  rw [he]
  have ha : IsClosed A := isClosed_iInter fun a => isClosed_Icc.preimage (hc a)
  have hb : IsClosed B := isClosed_iInter fun a =>
    isClosed_le ((chord_continuous a).sub ((hc a).smul continuous_const)).norm continuous_const
  exact (joint_compact (body_compact F C) p).inter_right (ha.inter hb)

theorem orderedJoint_compact [FiniteDimensional ℝ E]
    (F : E → ℝ) (C ε η : ℝ) (p : ι → E) :
    IsCompact (orderedJoint F C ε η p) := by
  rw [orderedJoint,Set.ofPred_and]
  refine (linked_compact F C ε p).inter_right ?_
  simp only [OrderedRates,Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    comparable_closed ((rate_continuous _).comp (chord_continuous a))
      ((rate_continuous _).comp (chord_continuous b)) _ _ _ _

end UniqueCFT.Rigidity.Velocity
end
