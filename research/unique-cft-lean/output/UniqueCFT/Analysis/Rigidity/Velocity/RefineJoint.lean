module

public import UniqueCFT.Analysis.Rigidity.Velocity.RefineShape
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.Sum

/-! Jointly compatible configurations of velocities. A fixed-size
configuration suffices for every smaller index set by repeating one
point, with no assumption that the listed points are distinct. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def joint (C : ℝ) (K : E → Set E) (p : ι → E) : Set (ι → E) :=
  {V | (∀ i, V i ∈ K (p i)) ∧ ∀ i j, link C (p i) (p j) (V i) (V j)}

def Together (S : Set E) (C : ℝ) (K : E → Set E) (n : ℕ) : Prop :=
  ∀ p : Fin n → E, (∀ i, p i ∈ S) → (joint C K p).Nonempty

def joined (S : Set E) (C : ℝ) (K : E → Set E) (p : ι → E) (t : ι × S) :=
  joint C K p ∩ (fun V : ι → E => V t.1) ⁻¹' partner C K (p t.1) t.2

variable {S : Set E} {C : ℝ} {K : E → Set E} {n : ℕ} {p : ι → E}

theorem joint_compact (h : ∀ x, IsCompact (K x)) (p : ι → E) :
    IsCompact (joint C K p) := by
  have he : joint C K p = (Set.univ.pi fun i => K (p i)) ∩
      ⋂ i, ⋂ j, {V : ι → E | link C (p i) (p j) (V i) (V j)} := by
    ext V
    simp only [joint,mem_ofPred_eq,mem_inter_iff,Set.mem_pi,Set.mem_univ,forall_true_left,
      mem_iInter]
  rw [he]
  refine (isCompact_univ_pi (fun i => h (p i))).inter_right
    (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
  have ht : Continuous (fun V : ι → E => (V i,V j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  exact (link_closed C (p i) (p j)).preimage ht

theorem joined_compact (h : ∀ x, IsCompact (K x)) (p : ι → E) (t : ι × S) :
    IsCompact (joined S C K p t) :=
  (joint_compact h p).inter_right
    ((partner_compact h _ _).isClosed.preimage (continuous_apply t.1))

theorem joint_convex (h : ∀ x, Convex ℝ (K x)) (p : ι → E) :
    Convex ℝ (joint C K p) := by
  intro V hV W hW a b ha hb he
  exact ⟨fun i => h _ (hV.1 i) (hW.1 i) ha hb he,
    fun i j => (hV.2 i j).mix (hW.2 i j) ha hb he⟩

theorem joined_convex (h : ∀ x, Convex ℝ (K x)) (p : ι → E) (t : ι × S) :
    Convex ℝ (joined S C K p t) := by
  intro V hV W hW a b ha hb he
  refine ⟨joint_convex h p hV.1 hW.1 ha hb he,
    h _ hV.2.1 hW.2.1 ha hb he,?_⟩
  obtain ⟨u,hu,hl⟩ := hV.2.2
  obtain ⟨v,hv,hr⟩ := hW.2.2
  exact ⟨_,h _ hu hv ha hb he,hl.mix hr ha hb he⟩

theorem Together.restrict (h : Together S C K n) (hs : S.Nonempty)
    [Fintype ι] (hc : Fintype.card ι ≤ n) (hp : ∀ i, p i ∈ S) :
    (joint C K p).Nonempty := by
  obtain ⟨z,hz⟩ := hs
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  let q : Fin n → S := Function.extend e (fun i => ⟨p i,hp i⟩) (fun _ => ⟨z,hz⟩)
  have he (i : ι) : (q (e i) : E) = p i := by
    unfold q
    rw [e.injective.extend_apply]
  obtain ⟨V,hV⟩ := h (fun i => q i) (fun i => (q i).property)
  exact ⟨fun i => V (e i),fun i => by simpa only [he] using hV.1 (e i),
    fun i j => by simpa only [he] using hV.2 (e i) (e j)⟩

end UniqueCFT.Rigidity.Velocity
end
