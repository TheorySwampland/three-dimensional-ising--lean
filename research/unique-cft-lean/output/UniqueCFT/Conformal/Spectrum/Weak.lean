module

public import UniqueCFT.Conformal.Spectrum.Range
public import UniqueCFT.Conformal.Spectrum.Reverse

/-! Extension of weak field identities from total families in the
energy graph. This applies both to the original Schwartz words and to
the range of each sufficiently large imaginary field shift. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge

open QFTInfra.WightmanAxiom QFTModel.Ising3D Entropy.PulseWord.Algebra Filter
open scoped Topology InnerProductSpace

variable {R : WightmanFamily 2} {f g : RealTest}

structure Controlled (R : WightmanFamily 2) (A : space R → space R) : Prop where
  zero : A 0 = 0
  add : ∀ {x y}, x ∈ (clock R).generatorDomain → y ∈ (clock R).generatorDomain →
    A (x+y) = A x + A y
  smul : ∀ (c : ℂ) {x}, x ∈ (clock R).generatorDomain → A (c • x) = c • A x
  limit : ∀ {x} {u : ℕ → space R}, x ∈ (clock R).generatorDomain →
    (∀ i, u i ∈ (clock R).generatorDomain) → Tendsto u atTop (𝓝 x) →
    Tendsto (fun i => H R (u i)) atTop (𝓝 (H R x)) →
    Tendsto (fun i => A (u i)) atTop (𝓝 (A x))

theorem Regular.controlled (F : Regular R f) : Controlled R F.value where
  zero := F.value_zero
  add := F.value_add
  smul := F.value_smul
  limit hx hv hu hh := F.testField.energy_bound.tendsto hx hv hu hh

theorem controlled_clm (L : space R →L[ℂ] space R) : Controlled R L where
  zero := L.map_zero
  add _ _ := L.map_add _ _
  smul _ _ _ := L.map_smul _ _
  limit _ _ hu _ := (L.continuous.tendsto _).comp hu

variable {A B : space R → space R} {a b : space R}

theorem Controlled.matrix (hA : Controlled R A) (hB : Controlled R B)
    {S : Set (Double.Space (space R))} (hs : Submodule.span ℂ S ≤ energyGraph R)
    (h : ∀ p ∈ S, ⟪A p.fst,a⟫_ℂ = ⟪B p.fst,b⟫_ℂ)
    {x : space R} (hx : x ∈ (clock R).generatorDomain)
    (ht : row R x ∈ (Submodule.span ℂ S).topologicalClosure) :
    ⟪A x,a⟫_ℂ = ⟪B x,b⟫_ℂ := by
  have hp (p) (hp : p ∈ Submodule.span ℂ S) : ⟪A p.fst,a⟫_ℂ = ⟪B p.fst,b⟫_ℂ := by
    induction hp using Submodule.span_induction with
    | mem p hp => exact h p hp
    | zero => simp [hA.zero,hB.zero]
    | add p q hp hq h₁ h₂ =>
      have dp := (mem_energyGraph.mp (hs hp)).1
      have dq := (mem_energyGraph.mp (hs hq)).1
      rw [WithLp.add_fst,hA.add dp dq,hB.add dp dq,inner_add_left,inner_add_left,h₁,h₂]
    | smul c p hp h₁ =>
      have dp := (mem_energyGraph.mp (hs hp)).1
      rw [WithLp.smul_fst,hA.smul c dp,hB.smul c dp,inner_smul_left,inner_smul_left,h₁]
  obtain ⟨z,hz,hl⟩ := mem_closure_iff_seq_limit.mp ht
  have hf : Tendsto (fun i => (z i).fst) atTop (𝓝 x) :=
    ((WithLp.continuous_fst 2 (space R) (space R)).tendsto _).comp hl
  have he : Tendsto (fun i => H R (z i).fst) atTop (𝓝 (H R x)) := by
    refine (((WithLp.continuous_snd 2 (space R) (space R)).tendsto _).comp hl).congr ?_
    exact fun i => (mem_energyGraph.mp (hs (hz i))).2.symm
  have hd (i) := (mem_energyGraph.mp (hs (hz i))).1
  exact tendsto_nhds_unique ((hA.limit hx hd hf he).inner tendsto_const_nhds)
    (((hB.limit hx hd hf he).inner tendsto_const_nhds).congr fun i => (hp _ (hz i)).symm)

theorem Controlled.words (hA : Controlled R A) (hB : Controlled R B)
    (h : ∀ u : List RealTest, ⟪A (vector R u),a⟫_ℂ = ⟪B (vector R u),b⟫_ℂ)
    {x : space R} (hx : x ∈ (clock R).generatorDomain) :
    ⟪A x,a⟫_ℂ = ⟪B x,b⟫_ℂ := by
  have hm : energyPairs R Diamond.time ≤ energyGraph R := by
    intro p hp
    exact finite_energyPair hp
  refine hA.matrix hB hm ?_ hx (energy_core hx)
  rintro _ ⟨u,rfl⟩
  exact h u

theorem Controlled.shifted (hA : Controlled R A) (hB : Controlled R B)
    (F : Regular R f) {t : ℝ} (ht : 2*F.C < |t|)
    (h : ∀ u ∈ hot R, ⟪A (F.shifted t u),a⟫_ℂ = ⟪B (F.shifted t u),b⟫_ℂ)
    {x : space R} (hx : x ∈ (clock R).generatorDomain) :
    ⟪A x,a⟫_ℂ = ⟪B x,b⟫_ℂ := by
  refine hA.matrix hB (F.rows_le t) ?_ hx ?_
  · rintro _ ⟨u,hu,rfl⟩
    exact h u hu
  · change row R x ∈ (F.rows t).topologicalClosure
    rw [F.rows_dense ht]
    exact row_mem hx

theorem Regular.weak (F : Regular R f) (G : Regular R g) (h : Separated f g)
    {x y : space R} (hx : x ∈ (clock R).generatorDomain) (hy : y ∈ (clock R).generatorDomain) :
    ⟪F.value x,G.value y⟫_ℂ = ⟪G.value x,F.value y⟫_ℂ := by
  refine F.controlled.words G.controlled (fun u => ?_) hx
  rw [← inner_conj_symm, ← inner_conj_symm (G.value (vector R u))]
  apply congrArg (starRingEnd ℂ)
  refine G.controlled.words F.controlled (fun v => ?_) hy
  rw [G.testField.acts,F.testField.acts,F.testField.acts,G.testField.acts]
  exact (inner_conj_symm ..).symm.trans
    ((congrArg (starRingEnd ℂ) (weak_locality R h u v)).trans (inner_conj_symm ..))

end UniqueCFT.GNS.Spectrum.Edge
end
