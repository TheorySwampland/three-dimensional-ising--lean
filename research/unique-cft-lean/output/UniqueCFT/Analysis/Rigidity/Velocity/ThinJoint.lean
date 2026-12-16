module

public import UniqueCFT.Analysis.Rigidity.Velocity.ThinShape
public import UniqueCFT.Analysis.Rigidity.Velocity.RefineJoint

/-! Compatible angular velocities on a fixed finite list. A neighbor
test retains the full list while constraining one of its coordinates.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def thinJoint (C ε : ℝ) (K : E → Set E) (p : ι → E) : Set (ι → E) :=
  {V | (∀ i, V i ∈ K (p i)) ∧ ∀ i j, parallel C ε (p i) (p j) (V i) (V j)}

def ThinTogether (S : Set E) (C ε : ℝ) (K : E → Set E) (n : ℕ) : Prop :=
  ∀ p : Fin n → E, (∀ i, p i ∈ S) → (thinJoint C ε K p).Nonempty

def thinCheck (S : Set E) (C ε : ℝ) (K : E → Set E) (p : ι → E) (t : ι × S) :=
  thinJoint C ε K p ∩ (fun V : ι → E => V t.1) ⁻¹'
    {u ∈ K (p t.1) | ∃ v ∈ K t.2, parallel C ε (p t.1) t.2 u v}

variable {S : Set E} {C ε : ℝ} {K : E → Set E} {n : ℕ} {p : ι → E}

theorem thinJoint_compact (h : ∀ x, IsCompact (K x)) (p : ι → E) :
    IsCompact (thinJoint C ε K p) := by
  have he : thinJoint C ε K p = (Set.univ.pi fun i => K (p i)) ∩
      ⋂ i, ⋂ j, {V : ι → E | parallel C ε (p i) (p j) (V i) (V j)} := by
    ext V
    simp only [thinJoint,mem_ofPred_eq,mem_inter_iff,Set.mem_pi,Set.mem_univ,forall_true_left,
      mem_iInter]
  rw [he]
  refine (isCompact_univ_pi (fun i => h (p i))).inter_right
    (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
  have ht : Continuous (fun V : ι → E => (V i,V j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  exact (parallel_closed C ε (p i) (p j)).preimage ht

theorem thinCheck_compact (h : ∀ x, IsCompact (K x)) (p : ι → E) (t : ι × S) :
    IsCompact (thinCheck S C ε K p t) :=
  (thinJoint_compact h p).inter_right
    ((parallel_partner h _ _).isClosed.preimage (continuous_apply t.1))

theorem thinCheck_convex (h : ∀ x, Convex ℝ (K x)) (p : ι → E) (t : ι × S) :
    Convex ℝ (thinCheck S C ε K p t) := by
  intro V hV W hW a b ha hb he
  refine ⟨⟨fun i => h _ (hV.1.1 i) (hW.1.1 i) ha hb he,
    fun i j => (hV.1.2 i j).mix (hW.1.2 i j) ha hb he⟩,
    h _ hV.2.1 hW.2.1 ha hb he,?_⟩
  obtain ⟨u,hu,hl⟩ := hV.2.2
  obtain ⟨v,hv,hr⟩ := hW.2.2
  exact ⟨_,h _ hu hv ha hb he,hl.mix hr ha hb he⟩

theorem ThinTogether.pull (h : ThinTogether S C ε K n)
    (e : ι ≃ Fin n) (hp : ∀ i, p i ∈ S) :
    (thinJoint C ε K p).Nonempty := by
  obtain ⟨V,hV⟩ := h (fun i => p (e.symm i)) (fun i => hp _)
  exact ⟨fun i => V (e i),fun i => by simpa only [Equiv.symm_apply_apply] using hV.1 (e i),
    fun i j => by simpa only [Equiv.symm_apply_apply] using hV.2 (e i) (e j)⟩

end UniqueCFT.Rigidity.Velocity
end
