module

public import UniqueCFT.Entropy.WordTest
import Mathlib.Tactic.Linarith

/-!
# Finite-side chain and symmetry after taking all tests

The finite chain identity refers to two matrix factors and an arbitrary
commuting partner. It implies full conditional symmetry using only inner
recovery with an adjoining algebra. No simultaneous transfer of the two
test factors is needed for symmetry.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B P Q X Y : VonNeumannAlgebra H} {Ω : H}

/-- The finite-factor mutual information chain rule, with each term
measured by its own variational integral. -/
def FiniteChain (Ω : H) : Prop :=
  ∀ {A B P : VonNeumannAlgebra H}, Factor A → Factor B →
    Apart A B → Apart P A → Apart P B →
    mutualInfo Ω (join A B) P =
      mutualInfo Ω A P + mutualInfo Ω B (join P A) - mutualInfo Ω B A

/-- Adjoining a fixed commuting partner preserves inner recovery. -/
def Adjoins (Ω : H) : Prop :=
  ∀ {S : ℕ → VonNeumannAlgebra H} {X P}, Matrices atTop S X → Apart P X →
    Inner Ω (fun n => join P (S n)) (join P X)

theorem FiniteChain.split (hf : FiniteChain Ω) (hΩ : ‖Ω‖ = 1)
    (ha : Factor A) (hb : Factor B) (hab : Apart A B)
    (hpq : P ≤ Q) (hqa : Apart Q A) (hqb : Apart Q B) :
    change Ω (join A B) P Q = change Ω A P Q + change Ω B (join P A) (join Q A) := by
  have hp := hf ha hb hab (hqa.mono hpq le_rfl) (hqb.mono hpq le_rfl)
  have hq := hf ha hb hab hqa hqb
  have hn := ha.mutual_mono hΩ hpq hqa.symm
  have hm := hb.mutual_mono hΩ (join_mono hpq le_rfl) (hqb.join_left hab).symm
  rw [change, change, change, ← ENNReal.ofReal_add (sub_nonneg.mpr hn) (sub_nonneg.mpr hm)]
  congr 1
  linarith only [hp, hq]

theorem FiniteChain.swap (hf : FiniteChain Ω) (hΩ : ‖Ω‖ = 1)
    (ha : Factor A) (hb : Factor B) (hab : Apart A B)
    (hpa : Apart P A) (hpb : Apart P B) :
    change Ω A P (join P B) = change Ω B P (join P A) := by
  have e := hf ha hb hab hpa hpb
  have e' := hf hb ha hab.symm hpb hpa
  rw [join_comm B A, mutual_swap hΩ hab] at e'
  unfold change
  congr 1
  linarith only [e, e']

theorem FiniteChain.info_le (hf : FiniteChain Ω) (hΩ : ‖Ω‖ = 1) (had : Adjoins Ω)
    (hx : Approximable X) (hxp : Apart X P) (hxy : Apart X Y) (hpy : Apart P Y) :
    chargeAt Ω P (join P X) Y ≤ chargeAt Ω P (join P Y) X := by
  obtain ⟨S, hs⟩ := hx
  apply chargeAt_le
  intro A ha hay
  have hpa := hpy.mono le_rfl hay
  have hxa := hxy.mono le_rfl hay
  have hi := (had hs hxp.symm).mutual_tendsto hΩ ha (hpa.join_left hxa).symm
  apply le_of_tendsto (ENNReal.tendsto_ofReal (hi.sub_const (mutualInfo Ω A P)))
  apply Eventually.of_forall
  intro n
  have hsa := hxa.mono (hs.subset n) le_rfl
  have hps := hxp.symm.mono le_rfl (hs.subset n)
  change change Ω A P (join P (S n)) ≤ _
  rw [FiniteChain.swap hf hΩ ha (hs.factor n) hsa.symm hpa hps]
  apply le_trans _ (change_le (hs.factor n) (hs.subset n) Ω P (join P Y))
  apply ENNReal.ofReal_mono
  exact sub_le_sub ((hs.factor n).mutual_mono hΩ (join_mono le_rfl hay)
    (hps.symm.join_right (hxy.mono (hs.subset n) le_rfl))) le_rfl

theorem FiniteChain.symmetric (hf : FiniteChain Ω) (hΩ : ‖Ω‖ = 1) (had : Adjoins Ω) :
    (vacuumGain Ω).Symmetric := by
  intro L D R hl hr hld hlr hdr
  exact le_antisymm (FiniteChain.info_le hf hΩ had hl hld hlr hdr)
    (FiniteChain.info_le hf hΩ had hr hdr.symm hlr.symm hld.symm)

end UniqueCFT.Entropy.PulseWord.Algebra
end
