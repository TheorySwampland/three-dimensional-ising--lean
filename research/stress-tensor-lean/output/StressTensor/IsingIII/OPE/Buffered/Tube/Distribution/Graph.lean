module

public import UniqueCFT.Field.Spectrum.Minkowski
import IsingI.Cluster

/-! Close the span of the prescribed product-test graph in the joint
Schwartz and Hilbert topologies. The two entries of the Gram relation
can have different arities. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube.Distribution

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n m : ℕ}

/-- A test can have several product presentations. Allowing dependence
on both entries also covers a continuous map already defined on tests. -/
abbrev Values (n : ℕ) (H : Type*) := (Fin n → RealTest) → Test 2 n → H

def generators (v : Values n H) : Set (Test 2 n × H) :=
  {p | ∃ f : Fin n → RealTest, (∀ x, p.1 x = ((∏ i, f i (x i) : ℝ) : ℂ)) ∧
    p.2 = v f p.1}

def graph (v : Values n H) : Submodule ℂ (Test 2 n × H) :=
  (Submodule.span ℂ (generators v)).topologicalClosure

theorem graph_closed (v : Values n H) : IsClosed (graph v : Set (Test 2 n × H)) :=
  Submodule.isClosed_topologicalClosure _

theorem graph_mem (v : Values n H) (f : Fin n → RealTest) (F : Test 2 n)
    (hf : ∀ x, F x = ((∏ i, f i (x i) : ℝ) : ℂ)) : (F,v f F) ∈ graph v := by
  exact (Submodule.le_topologicalClosure (Submodule.span ℂ (generators v)))
    (Submodule.subset_span ⟨f,hf,rfl⟩)

/-- The first coordinates are dense before any norm or positivity
hypothesis on the prescribed vectors is used. -/
theorem graph_approx (v : Values n H) (F : Test 2 n) :
    ∃ (p : ℕ → Test 2 n) (u : ℕ → H), Tendsto p atTop (𝓝 F) ∧
      ∀ i, (p i,u i) ∈ graph v := by
  let S := (graph v).map (LinearMap.fst ℂ (Test 2 n) H)
  have hd : Dense (S : Set (Test 2 n)) := by
    refine (IsingI.schwartzTensorDensity n).mono ?_
    apply Submodule.span_le.mpr
    rintro G ⟨f,hf⟩
    exact ⟨(G,v f G),graph_mem v f G hf,rfl⟩
  obtain ⟨p,hp,hF⟩ := mem_closure_iff_seq_limit.mp (hd F)
  have h (i : ℕ) : ∃ y : H, (p i,y) ∈ graph v := by
    obtain ⟨⟨G,y⟩,hy,hG⟩ := hp i
    change G = p i at hG
    subst G
    exact ⟨y,hy⟩
  choose u hu using h
  exact ⟨p,u,hF,hu⟩

/-- Any continuous linear map agreeing on all product presentations
has its whole graph in the closed span. -/
theorem graph_of_map (v : Values n H) (V : Test 2 n →L[ℂ] H)
    (hv : ∀ (f : Fin n → RealTest) (F : Test 2 n),
      (∀ x, F x = ((∏ i, f i (x i) : ℝ) : ℂ)) → V F = v f F)
    (F : Test 2 n) : (F,V F) ∈ graph v := by
  let L := (ContinuousLinearMap.id ℂ (Test 2 n)).prod V
  let S := (graph v).comap L.toLinearMap
  have hc : IsClosed (S : Set (Test 2 n)) := (graph_closed v).preimage L.continuous
  change F ∈ S
  refine hc.closure_subset_iff.mpr ?_ (IsingI.schwartzTensorDensity n F)
  apply Submodule.span_le.mpr
  rintro G ⟨f,hf⟩
  change (G,V G) ∈ graph v
  rw [hv f G hf]
  exact graph_mem v f G hf

private theorem graph_induction (v : Values n H) {P : Test 2 n × H → Prop}
    (hc : IsClosed {p | P p})
    (h : ∀ (f : Fin n → RealTest) (F : Test 2 n),
      (∀ x, F x = ((∏ i, f i (x i) : ℝ) : ℂ)) → P (F,v f F))
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ (c : ℂ) x, P x → P (c • x)) {p : Test 2 n × H} (hp : p ∈ graph v) : P p := by
  change p ∈ closure (Submodule.span ℂ (generators v) : Set (Test 2 n × H)) at hp
  refine hc.closure_subset_iff.mpr ?_ hp
  intro q hq
  change P q
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨F,y⟩ := q
    obtain ⟨f,hf,hy⟩ := hq
    change y = v f F at hy
    subst y
    exact h f F hf
  | zero => exact hz
  | add x y _ _ hx hy => exact ha x y hx hy
  | smul c x _ hx => exact hs c x hx

theorem pairing_continuous (W : Test 2 (n+m) →L[ℂ] ℂ) :
    Continuous (fun p : Test 2 n × Test 2 m => W (p.1.conjTensorProduct p.2)) :=
  W.continuous.comp (OSReconstruction.conjTensorProduct_continuous_closure
    (d := 2) (n := n) (m := m))

/-- Extend first in the conjugate-linear slot and then in the linear
slot. The same argument applies to two different graph prescriptions. -/
theorem graph_gram {v : Values n H} {w : Values m H} (W : Test 2 (n+m) →L[ℂ] ℂ)
    (h : ∀ (f : Fin n → RealTest) (g : Fin m → RealTest) (F : Test 2 n) (G : Test 2 m),
      (∀ x, F x = ((∏ i, f i (x i) : ℝ) : ℂ)) →
      (∀ x, G x = ((∏ i, g i (x i) : ℝ) : ℂ)) →
      ⟪v f F,w g G⟫_ℂ = W (F.conjTensorProduct G))
    {F : Test 2 n} {G : Test 2 m} {x y : H}
    (hx : (F,x) ∈ graph v) (hy : (G,y) ∈ graph w) :
    ⟪x,y⟫_ℂ = W (F.conjTensorProduct G) := by
  have hc := pairing_continuous W
  have hleft (g : Fin m → RealTest) (B : Test 2 m)
      (hg : ∀ z, B z = ((∏ i, g i (z i) : ℝ) : ℂ)) :
      ⟪x,w g B⟫_ℂ = W (F.conjTensorProduct B) := by
    refine graph_induction v
      (P := fun p => ⟪p.2,w g B⟫_ℂ = W (p.1.conjTensorProduct B))
      ?_ (fun f A hf => h f g A B hf hg) ?_ ?_ ?_ hx
    · exact isClosed_eq (continuous_snd.inner continuous_const)
        (hc.comp (continuous_fst.prodMk (continuous_const (y := B))))
    · rw [Prod.snd_zero, Prod.fst_zero, inner_zero_left,
        SchwartzMap.conjTensorProduct_zero_left, map_zero]
    · intro p q hp hq
      rw [Prod.snd_add, Prod.fst_add, inner_add_left,
        SchwartzMap.conjTensorProduct_add_left, map_add, hp, hq]
    · intro c p hp
      rw [Prod.smul_snd, Prod.smul_fst, inner_smul_left,
        SchwartzMap.conjTensorProduct_smul_left, map_smul, smul_eq_mul, hp]
  refine graph_induction w
    (P := fun q => ⟪x,q.2⟫_ℂ = W (F.conjTensorProduct q.1))
    ?_ hleft ?_ ?_ ?_ hy
  · exact isClosed_eq (continuous_const.inner continuous_snd)
      (hc.comp ((continuous_const (y := F)).prodMk continuous_fst))
  · rw [Prod.snd_zero, Prod.fst_zero, inner_zero_right,
      SchwartzMap.conjTensorProduct_zero_right, map_zero]
  · intro p q hp hq
    rw [Prod.snd_add, Prod.fst_add, inner_add_right,
      SchwartzMap.conjTensorProduct_add_right, map_add, hp, hq]
  · intro c p hp
    rw [Prod.smul_snd, Prod.smul_fst, inner_smul_right,
      SchwartzMap.conjTensorProduct_smul_right, map_smul, smul_eq_mul, hp]

end StressTensor.IsingIII.OPE.Buffered.Tube.Distribution
end
