module

public import UniqueCFT.Analysis.Rigidity.Velocity.Sample

/-! Two applications of Helly's theorem with shared first coordinates.
The outer test fixes the common velocity, the inner test fixes one
auxiliary value per group. Neither number of tests depends on the groups. -/

@[expose] public section
namespace UniqueCFT.Rigidity.Velocity

open Set

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {J : I → Type*}

abbrev Outer (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Fin (Module.finrank ℝ E + 1)

theorem helly_groups_space {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] (K : (i : I) → J i → Set (E × G))
    (hc : ∀ i j, Convex ℝ (K i j)) (hk : ∀ i j, IsCompact (K i j))
    (hf : ∀ (p : Outer E → I) (q : ∀ a, Outer (E × G) → J (p a)),
      ∃ u : E, ∀ a, ∃ r : G, ∀ b, (u,r) ∈ K (p a) (q a b)) :
    ∃ u : E, ∀ i, ∃ r : G, ∀ j, (u,r) ∈ K i j := by
  let T := Σ i, Outer (E × G) → J i
  let L (t : T) := ⋂ b, K t.1 (t.2 b)
  let U (t : T) := Prod.fst '' L t
  have hU (t) : Convex ℝ (U t) :=
    (convex_iInter (fun b => hc t.1 (t.2 b))).linear_image (LinearMap.fst ℝ E G)
  have hU' (t) : IsCompact (U t) := by
    have h : IsCompact (L t) :=
      (hk t.1 (t.2 0)).of_isClosed_subset
        (isClosed_iInter fun b => (hk t.1 (t.2 b)).isClosed) (iInter_subset _ 0)
    exact h.image continuous_fst
  have hT (p : Outer E → T) : ∃ u, ∀ a, u ∈ U (p a) := by
    obtain ⟨u,h⟩ := hf (fun a => (p a).1) (fun a => (p a).2)
    refine ⟨u,fun a => ?_⟩
    obtain ⟨r,hr⟩ := h a
    exact ⟨(u,r),mem_iInter.mpr hr,rfl⟩
  obtain ⟨u,hu⟩ := helly_sample le_rfl hU hU' hT
  refine ⟨u,fun i => ?_⟩
  let A := fun j => K i j ∩ {b | b.1 = u}
  have ha (j) : Convex ℝ (A j) := by
    apply (hc i j).inter
    intro x hx y hy a b _ _ he
    change x.1 = u at hx
    change y.1 = u at hy
    change a • x.1 + b • y.1 = u
    rw [hx,hy,← add_smul,he,one_smul]
  have ha' (j) : IsCompact (A j) :=
    (hk i j).inter_right (isClosed_eq continuous_fst continuous_const)
  have ht (q : Outer (E × G) → J i) : ∃ v, ∀ b, v ∈ A (q b) := by
    obtain ⟨v,hv,he⟩ := hu ⟨i,q⟩
    exact ⟨v,fun b => ⟨mem_iInter.mp hv b,he⟩⟩
  obtain ⟨v,hv⟩ := helly_sample le_rfl ha ha' ht
  refine ⟨v.2,fun j => ?_⟩
  have he : v.1 = u := (hv j).2
  rw [← he,Prod.eta]
  exact (hv j).1

theorem helly_groups (K : (i : I) → J i → Set (E × ℝ))
    (hc : ∀ i j, Convex ℝ (K i j)) (hk : ∀ i j, IsCompact (K i j))
    (hf : ∀ (p : Outer E → I) (q : ∀ a, Outer (E × ℝ) → J (p a)),
      ∃ u : E, ∀ a, ∃ r : ℝ, ∀ b, (u,r) ∈ K (p a) (q a b)) :
    ∃ u : E, ∀ i, ∃ r : ℝ, ∀ j, (u,r) ∈ K i j :=
  helly_groups_space K hc hk hf

end UniqueCFT.Rigidity.Velocity
