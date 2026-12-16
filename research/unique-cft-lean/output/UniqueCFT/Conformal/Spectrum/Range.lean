module

public import UniqueCFT.Conformal.Spectrum.Coercive

/-! Large imaginary shifts of a field on the heat range are total in
the Hamiltonian graph norm. The orthogonal projection of a graph pair
onto the closure of those shifted pairs leaves an annihilator, and the
commutator estimate forces this remainder to vanish. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge

open QFTInfra.WightmanAxiom QFTModel.Ising3D Filter Entropy.PulseWord.Algebra
open scoped InnerProductSpace Topology

variable {R : WightmanFamily 2} {f : RealTest} {t : ℝ}

def energyGraph (R : WightmanFamily 2) : Submodule ℂ (Double.Space (space R)) where
  carrier := {z | z.fst ∈ (clock R).generatorDomain ∧ H R z.fst = z.snd}
  zero_mem' := energy_zero R
  add_mem' := by
    rintro x y ⟨hx,he⟩ ⟨hy,hf⟩
    exact ⟨(energy_add hx hy).1,(energy_add hx hy).2.trans (congrArg₂ (· + ·) he hf)⟩
  smul_mem' := by
    rintro c x ⟨hx,he⟩
    exact ⟨(energy_smul c hx).1,(energy_smul c hx).2.trans (congrArg (c • ·) he)⟩

theorem mem_energyGraph {z : Double.Space (space R)} :
    z ∈ energyGraph R ↔ z.fst ∈ (clock R).generatorDomain ∧ H R z.fst = z.snd := Iff.rfl

theorem energyGraph_closed (R : WightmanFamily 2) :
    IsClosed (energyGraph R : Set (Double.Space (space R))) := by
  apply isSeqClosed_iff_isClosed.mp
  intro z x hz ht
  have he (i : ℕ) := mem_energyGraph.mp (hz i)
  refine closed_energy (clock R) (f := fun i => (z i).fst)
    (Eventually.of_forall fun i => (he i).1)
    (((WithLp.continuous_fst 2 (space R) (space R)).tendsto _).comp ht) ?_
  refine (((WithLp.continuous_snd 2 (space R) (space R)).tendsto _).comp ht).congr ?_
  exact fun i => (he i).2.symm

def row (R : WightmanFamily 2) (x : space R) := Double.pair x (H R x)

theorem row_mem {x : space R} (hx : x ∈ (clock R).generatorDomain) :
    row R x ∈ energyGraph R := ⟨hx,rfl⟩

namespace Regular

variable (F : Regular R f)

def rows (t : ℝ) : Submodule ℂ (Double.Space (space R)) :=
  Submodule.span ℂ {p | ∃ y ∈ hot R, p = row R (F.shifted t y)}

theorem rows_le (t : ℝ) : F.rows t ≤ energyGraph R := by
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,rfl⟩
  exact row_mem (F.shifted_mem hy)

theorem rows_dense (ht : 2 * F.C < |t|) :
    (F.rows t).topologicalClosure = energyGraph R := by
  let W := (F.rows t).topologicalClosure
  have hW : W ≤ energyGraph R :=
    Submodule.topologicalClosure_minimal _ (F.rows_le t) (energyGraph_closed R)
  refine le_antisymm hW ?_
  intro v hv
  let z := v - W.starProjection v
  have hz : z ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal v
  obtain ⟨hx,he⟩ := mem_energyGraph.mp
    ((energyGraph R).sub_mem hv (hW (W.starProjection_apply_mem v)))
  have h₁ : z.fst = 0 := by
    apply F.annihilator_zero ht hx
    intro y hy
    have hmem : row R (F.shifted t y) ∈ W :=
      (F.rows t).le_topologicalClosure (Submodule.subset_span ⟨y,hy,rfl⟩)
    have e : H R z.fst = z.snd := he
    rw [e]
    exact (Submodule.mem_orthogonal' _ _).mp hz _ hmem
  have h₂ : z.snd = 0 := he.symm.trans
    ((congrArg (H R) h₁).trans (energy_zero R).2)
  have h₃ : z = 0 := WithLp.ofLp_injective 2 (Prod.ext h₁ h₂)
  exact (sub_eq_zero.mp h₃).symm ▸ W.starProjection_apply_mem v

theorem approx_shifted (ht : 2*F.C < |t|) {x : space R}
    (hx : x ∈ (clock R).generatorDomain) :
    ∃ z : ℕ → Double.Space (space R), (∀ i, z i ∈ F.rows t) ∧
      Tendsto (fun i => (z i).fst) atTop (𝓝 x) ∧
      Tendsto (fun i => H R (z i).fst) atTop (𝓝 (H R x)) := by
  have h : row R x ∈ (F.rows t).topologicalClosure := by rw [F.rows_dense ht]; exact row_mem hx
  obtain ⟨z,hz,hl⟩ := mem_closure_iff_seq_limit.mp h
  refine ⟨z,hz,((WithLp.continuous_fst 2 (space R) (space R)).tendsto _).comp hl,?_⟩
  refine (((WithLp.continuous_snd 2 (space R) (space R)).tendsto _).comp hl).congr ?_
  exact fun i => (mem_energyGraph.mp (F.rows_le t (hz i))).2.symm

end Regular
end UniqueCFT.GNS.Spectrum.Edge
end
