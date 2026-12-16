module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! An update on a compact set described by physical samples.
Uniform control of each scalar observable of the image gives
a single-valued continuous update on the closure of the source. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.CompactGraph

open Filter Set
open scoped Topology Classical

variable {X : Type*} [MetricSpace X] {K : Set X} {G : Set (X × X)}

theorem exists_map [Zero X] (hg : IsCompact G)
    (hs : ∀ x y z, (x,y) ∈ G → (x,z) ∈ G → y = z) :
    ∃ T : X → X, UniformContinuousOn T (Prod.fst '' G) ∧
      ∀ x y, (x,y) ∈ G ↔ x ∈ Prod.fst '' G ∧ T x = y := by
  have := isCompact_iff_compactSpace.mp hg
  let P := fun w : G => w.val.1
  have hP : Function.Injective P := by
    rintro ⟨⟨a,b⟩,hb⟩ ⟨⟨c,d⟩,hd⟩ (he : a = c)
    subst c
    simpa only [Subtype.mk.injEq, Prod.mk.injEq, true_and] using
      (show a = a ∧ b = d from ⟨rfl,hs _ _ _ hb hd⟩)
  have hpc : Continuous P := continuous_fst.comp continuous_subtypeVal
  let S := Prod.fst '' G
  have h (x : S) : ∃ y : G, P y = x.val := by
    obtain ⟨y,hy,he⟩ := x.property
    exact ⟨⟨y,hy⟩,he⟩
  choose g hg' using h
  have hc : Continuous g := (hpc.isClosedEmbedding hP).isEmbedding.continuous_iff.mpr
    (show Continuous (P ∘ g) from (show P ∘ g = Subtype.val from funext hg').symm ▸
      continuous_subtypeVal)
  let T := fun x => if hx : x ∈ S then (g ⟨x,hx⟩).val.2 else 0
  have ht : ContinuousOn T S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfunc : S.domRestrict T = fun x : S => (g x).val.2 := by
      funext x
      exact dite_eq_left x.property
    rw [hfunc]
    exact continuous_snd.comp (continuous_subtypeVal.comp hc)
  have hgraph (x) (hx : x ∈ S) : (x,T x) ∈ G := by
    rw [show T x = _ from dite_eq_left hx]
    have he := hg' ⟨x,hx⟩
    change (g ⟨x,hx⟩).val.1 = x at he
    exact (Prod.ext he rfl : (g ⟨x,hx⟩).val = (x,(g ⟨x,hx⟩).val.2)) ▸ (g ⟨x,hx⟩).property
  refine ⟨T,(hg.image continuous_fst).uniformContinuousOn_of_continuous ht,fun x y => ?_⟩
  constructor
  · intro hxy
    have hx : x ∈ S := ⟨(x,y),hxy,rfl⟩
    exact ⟨hx,hs _ _ _ (hgraph x hx) hxy⟩
  · rintro ⟨hx,rfl⟩
    exact hgraph x hx

theorem single {I : Type*} (hK : IsCompact K) (hG : G ⊆ K ×ˢ K) (f : I → X → ℝ)
    (hc : ∀ i, Continuous (f i))
    (he : ∀ x ∈ K, ∀ y ∈ K, (∀ i, f i x = f i y) → x = y)
    (hu : ∀ i, ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ u ∈ G, ∀ v ∈ G,
      dist u.1 v.1 < δ → dist (f i u.2) (f i v.2) < ε)
    (x y z : X) (hy : (x,y) ∈ closure G) (hz : (x,z) ∈ closure G) : y = z := by
  have hsub := closure_minimal hG (hK.prod hK).isClosed
  obtain ⟨u,hum,hu'⟩ := mem_closure_iff_seq_limit.mp hy
  obtain ⟨v,hvm,hv'⟩ := mem_closure_iff_seq_limit.mp hz
  refine he y (hsub hy).2 z (hsub hz).2 fun i => ?_
  have ht : Tendsto (fun j => dist (f i (u j).2) (f i (v j).2)) atTop
      (𝓝 (dist (f i y) (f i z))) :=
    ((hc i).continuousAt.tendsto.comp hu'.snd_nhds).dist ((hc i).continuousAt.tendsto.comp hv'.snd_nhds)
  have hm : Tendsto (fun j => dist (u j).1 (v j).1) atTop (𝓝 0) := by
    simpa only [dist_self] using hu'.fst_nhds.dist hv'.fst_nhds
  by_contra hn
  obtain ⟨δ,hd,h⟩ := hu i _ (half_pos (dist_pos.mpr hn))
  have hl := le_of_tendsto ht ((hm.eventually_lt_const hd).mono
    (fun j hj => (h _ (hum j) _ (hvm j) hj).le))
  exact (half_lt_self (dist_pos.mpr hn)).not_ge hl

theorem complete [Zero X] {I : Type*} (hK : IsCompact K) (hG : G ⊆ K ×ˢ K) (f : I → X → ℝ)
    (hc : ∀ i, Continuous (f i))
    (he : ∀ x ∈ K, ∀ y ∈ K, (∀ i, f i x = f i y) → x = y)
    (hu : ∀ i, ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ u ∈ G, ∀ v ∈ G,
      dist u.1 v.1 < δ → dist (f i u.2) (f i v.2) < ε) :
    ∃ (D : Set X) (T : X → X), IsCompact D ∧ D ⊆ K ∧ MapsTo T D K ∧ UniformContinuousOn T D ∧
      ∀ x y, (x,y) ∈ closure G ↔ x ∈ D ∧ T x = y := by
  have hs := closure_minimal hG (hK.prod hK).isClosed
  have hg := (hK.prod hK).of_isClosed_subset isClosed_closure hs
  obtain ⟨T,ht,ht'⟩ := exists_map hg (single hK hG f hc he hu)
  refine ⟨_,T,hg.image continuous_fst,?_,?_,ht,ht'⟩
  · rintro _ ⟨_,hp,rfl⟩
    exact (hs hp).1
  · intro x hx
    exact (hs ((ht' x _).mpr ⟨hx,rfl⟩)).2

end UniqueCFT.CompactGraph
end
