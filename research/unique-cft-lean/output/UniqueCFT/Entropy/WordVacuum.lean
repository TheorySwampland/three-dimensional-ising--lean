module

public import UniqueCFT.Entropy.WordModular
public import UniqueCFT.Entropy.WordAdjoin
import Mathlib.Tactic.Linarith

/-!
# Duality using interior matrix factors

The approximating matrices can be placed strictly inside the testing
region, leaving a commuting subregion with cyclic vacuum. The exterior
also has a cyclic vacuum. Two applications of modular conjugation then
supply approximation of each relative commutant. Only this particular
sequence of tests is needed to recover the exterior fee.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A P Q X : VonNeumannAlgebra H} {Ω : H}

theorem Recovery.relative (hr : Recovery Ω) (hm : Modular Ω)
    (hx : Approximable X) (hx' : Cyclic X.commutant Ω)
    (ha : Factor A) (hax : A ≤ X) (hy : Cyclic (meet X A.commutant) Ω) :
    Approximable (meet X A.commutant) := by
  have hyx : meet X A.commutant ≤ X := (le_meet.mp le_rfl).1
  have hc := Modular.commutant hm (hy.mono hyx) hx' hx
  have he : Apart A X.commutant := by
    rwa [Apart, VonNeumannAlgebra.commutant_commutant]
  have hj := hr.join_approximable hc ha.approximable he.symm
  have hs : (join X.commutant A).commutant = meet X A.commutant := by
    rw [commutant_join, VonNeumannAlgebra.commutant_commutant]
  have hv : Cyclic (join X.commutant A).commutant Ω := hs.symm ▸ hy
  rw [← hs]
  exact Modular.commutant hm (hx'.mono (le_join_left _ _)) hv hj

/-- Geometric reserve for each matrix approximation. The spare region
can shrink with the approximation index. -/
structure Interior (Ω : H) (X : VonNeumannAlgebra H) where
  seq : ℕ → VonNeumannAlgebra H
  matrix : Matrices atTop seq X
  exterior : Cyclic X.commutant Ω
  reserve : ∀ n, ∃ L, L ≤ X ∧ Apart L (seq n) ∧ Cyclic L Ω

theorem Interior.relative (p : Interior Ω X) (hr : Recovery Ω) (hm : Modular Ω) (n : ℕ) :
    Approximable (meet X (p.seq n).commutant) := by
  obtain ⟨L, hl, hs, hv⟩ := p.reserve n
  exact hr.relative hm ⟨_, p.matrix⟩ p.exterior (p.matrix.factor n)
    (p.matrix.subset n) (hv.mono (le_meet.mpr ⟨hl, hs⟩))

/-- A test is either an individual matrix factor or a geometric region
with an interior exhaustion. -/
def spatialGain (Ω : H) : Gain H :=
  ⟨fun X => Factor X ∨ Nonempty (Interior Ω X), chargeAt Ω⟩

theorem spatial_approximable (hx : (spatialGain Ω).test X) : Approximable X := by
  change Factor X ∨ Nonempty (Interior Ω X) at hx
  rcases hx with h | hh
  · exact h.approximable
  · obtain ⟨p⟩ := hh
    exact ⟨_, p.matrix⟩

theorem Recovery.factor_charge (hr : Recovery Ω) (hx : Factor X) (hpq : P ≤ Q)
    (hq : Apart Q X) : chargeAt Ω P Q X = change Ω X P Q := by
  have hm : Matrices atTop (fun _ : ℕ => X) X := by
    refine ⟨fun _ => hx, fun _ => le_rfl, ?_⟩
    intro x h
    exact ⟨fun _ => x, ‖x‖, fun _ => h, fun _ => le_rfl,
      fun _ => ⟨tendsto_const_nhds, tendsto_const_nhds⟩⟩
  exact tendsto_nhds_unique (Transfers.tendsto (hr.single hm) hm hpq hq) tendsto_const_nhds

theorem Recovery.factor_dual (hr : Recovery Ω) (hp : Purifies Ω)
    (hx : Factor X) (hpq : P ≤ Q) (hq : Apart Q X) :
    chargeAt Ω (cap Q X) (cap P X) X = chargeAt Ω P Q X := by
  obtain ⟨s, hs⟩ := hp hx
  rw [hr.factor_charge hx (cap_anti hpq X) (cap_apart P X),
    hr.factor_charge hx hpq hq, change, change]
  congr 1
  linarith only [hs _ hq, hs _ (hq.mono hpq le_rfl)]

theorem Recovery.spatial_dual (hr : Recovery Ω) (hp : Purifies Ω) (hm : Modular Ω)
    (hc : (vacuumGain Ω).Chain) : (spatialGain Ω).Dual := by
  intro P Q X hpq hq hx
  change Factor X ∨ Nonempty (Interior Ω X) at hx
  rcases hx with hf | hh
  · exact (hr.factor_dual hp hf hpq hq).le
  · obtain ⟨p⟩ := hh
    have ht := Transfers.tendsto (hr.single p.matrix) p.matrix
      (cap_anti hpq X) (cap_apart P X)
    exact le_of_tendsto ht (Eventually.of_forall fun n => Purifies.test_le hp hc
      (p.matrix.factor n) (p.matrix.subset n) (p.relative hr hm n) hpq hq)

theorem Recovery.spatial_chain (hr : Recovery Ω) (hΩ : ‖Ω‖ = 1)
    (hf : FiniteChain Ω) (had : Adjoins Ω) : (spatialGain Ω).Chain where
  inclusion hpq hqt ht hx := (hr.chain hΩ hf had).inclusion hpq hqt ht (spatial_approximable hx)
  split hpq hqx hqy hxy hx hy := hr.split hΩ hf had hpq hqx hqy hxy
    (spatial_approximable hx) (spatial_approximable hy)

theorem FiniteChain.spatial_symmetric (hf : FiniteChain Ω) (hΩ : ‖Ω‖ = 1)
    (had : Adjoins Ω) : (spatialGain Ω).Symmetric := by
  intro L D R hl hr hld hlr hdr
  exact FiniteChain.symmetric hf hΩ had (spatial_approximable hl)
    (spatial_approximable hr) hld hlr hdr

/-- Analytic inputs for the concrete vector-state construction. -/
structure Vacuum (Ω : H) : Prop where
  unit : ‖Ω‖ = 1
  finite : FiniteChain Ω
  recovery : Recovery Ω
  purity : Purifies Ω
  modular : Modular Ω

theorem Vacuum.chain (v : Vacuum Ω) : (spatialGain Ω).Chain :=
  v.recovery.spatial_chain v.unit v.finite (adjoins Ω)

theorem Vacuum.symmetric (v : Vacuum Ω) : (spatialGain Ω).Symmetric :=
  FiniteChain.spatial_symmetric v.finite v.unit (adjoins Ω)

theorem Vacuum.dual (v : Vacuum Ω) : (spatialGain Ω).Dual :=
  v.recovery.spatial_dual v.purity v.modular (v.recovery.chain v.unit v.finite (adjoins Ω))

end UniqueCFT.Entropy.PulseWord.Algebra
end
