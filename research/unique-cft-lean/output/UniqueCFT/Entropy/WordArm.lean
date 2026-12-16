module

public import UniqueCFT.Entropy.WordFinite
public import UniqueCFT.Entropy.WordIntrinsic
import Mathlib.Tactic.Linarith

/-!
# Unconditional chain law on matrix-approximable arms

If each of the four spatial pieces admits internal matrix approximation,
the actual vector-state information satisfies both cut identities. The
central disk may be infinite-dimensional. The only state hypothesis is
normalization of the vacuum vector.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology TopologicalSpace
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P A B X Y Z : VonNeumannAlgebra H}

theorem Approximable.finite_swap (hp : Approximable P) (hΩ : ‖Ω‖ = 1)
    (ha : Factor A) (hb : Factor B) (hab : Apart A B)
    (hpa : Apart P A) (hpb : Apart P B) :
    change Ω A P (join P B) = change Ω B P (join P A) := by
  have e := chain_approximable hΩ ha hb hp hab hpa hpb
  have e' := chain_approximable hΩ hb ha hp hab.symm hpb hpa
  rw [join_comm B A, mutual_swap hΩ hab] at e'
  unfold change
  congr 1
  linarith only [e, e']

/-- One fixed test on the second arm can be compared with the complete
information using the opposite arm as testing algebra. -/
theorem Approximable.test_le (hp : Approximable P) (hΩ : ‖Ω‖ = 1)
    (hx : Approximable X) (ha : Factor A) (hay : A ≤ Y)
    (hpx : Apart P X) (hpy : Apart P Y) (hxy : Apart X Y) :
    change Ω A P (join P X) ≤ chargeAt Ω P (join P Y) X := by
  obtain ⟨S, hs⟩ := hx
  have hpa := hpy.mono le_rfl hay
  have hxa := hxy.mono le_rfl hay
  have hi := (hs.adjoin P Ω).mutual_tendsto hΩ ha (hpa.join_left hxa).symm
  apply le_of_tendsto (ENNReal.tendsto_ofReal (hi.sub_const (mutualInfo Ω A P)))
  apply Eventually.of_forall
  intro n
  have hsa := hxa.mono (hs.subset n) le_rfl
  have hps := hpx.mono le_rfl (hs.subset n)
  change change Ω A P (join P (S n)) ≤ _
  rw [hp.finite_swap hΩ ha (hs.factor n) hsa.symm hpa hps]
  apply le_trans _ (change_le (hs.factor n) (hs.subset n) Ω P (join P Y))
  exact ENNReal.ofReal_mono (sub_le_sub ((hs.factor n).mutual_mono hΩ (join_mono le_rfl hay)
    (hps.symm.join_right (hxy.mono (hs.subset n) le_rfl))) le_rfl)

theorem Approximable.symmetry (hp : Approximable P) (hΩ : ‖Ω‖ = 1)
    (hx : Approximable X) (hy : Approximable Y)
    (hpx : Apart P X) (hpy : Apart P Y) (hxy : Apart X Y) :
    chargeAt Ω P (join P X) Y = chargeAt Ω P (join P Y) X :=
  le_antisymm (chargeAt_le fun _ ha hay => hp.test_le hΩ hx ha hay hpx hpy hxy)
    (chargeAt_le fun _ ha hax => hp.test_le hΩ hy ha hax hpy hpx hxy.symm)

theorem Approximable.arm_tendsto (hp : Approximable P) (hΩ : ‖Ω‖ = 1)
    (hx : Approximable X) {S : ℕ → VonNeumannAlgebra H} (hs : Matrices atTop S Y)
    (hpx : Apart P X) (hpy : Apart P Y) (hxy : Apart X Y) :
    Tendsto (fun n => change Ω (S n) P (join P X)) atTop (𝓝 (chargeAt Ω P (join P X) Y)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro r hr
    rw [hp.symmetry hΩ hx ⟨_, hs⟩ hpx hpy hxy] at hr
    simp only [chargeAt, lt_iSup_iff] at hr
    obtain ⟨A, ha, hax, hr⟩ := hr
    have hpa := hpx.mono le_rfl hax
    have hay := hxy.mono hax le_rfl
    have ht := (hs.adjoin P Ω).mutual_tendsto hΩ ha (hpa.symm.join_right hay)
    have hh := ENNReal.tendsto_ofReal (ht.sub_const (mutualInfo Ω A P))
    filter_upwards [hh.eventually_const_lt hr] with n hn
    have hps := hpy.mono le_rfl (hs.subset n)
    have has := hay.mono le_rfl (hs.subset n)
    change r < change Ω A P (join P (S n)) at hn
    rw [hp.finite_swap hΩ ha (hs.factor n) has hpa hps] at hn
    exact hn.trans_le (ENNReal.ofReal_mono (sub_le_sub ((hs.factor n).mutual_mono hΩ
      (join_mono le_rfl hax) ((hpy.join_left hxy).symm.mono (hs.subset n) le_rfl)) le_rfl))
  · intro r hr
    exact Eventually.of_forall fun n => (change_le (hs.factor n) (hs.subset n) _ _ _).trans_lt hr

variable [SeparableSpace H]

/-- Splitting the second arm can be done on one common sequence in the
first arm. All terms are nonnegative extended reals. -/
theorem Approximable.arm_split (hp : Approximable P) (hΩ : ‖Ω‖ = 1)
    (hx : Approximable X) (hy : Approximable Y) (hz : Approximable Z)
    (hpx : Apart P X) (hpy : Apart P Y) (hpz : Apart P Z)
    (hxy : Apart X Y) (hxz : Apart X Z) (hyz : Apart Y Z) :
    chargeAt Ω P (join P X) (join Y Z) =
      chargeAt Ω P (join P X) Y + chargeAt Ω (join P Y) (join (join P Y) X) Z := by
  have : Nontrivial H := ⟨Ω, 0, by intro h; simp [h] at hΩ⟩
  have hj := hy.join_of_apart hz hyz
  have hk := hp.join_of_apart hy hpy
  rw [hp.symmetry hΩ hx hj hpx (hpy.join_right hpz) (hxy.join_right hxz),
    hp.symmetry hΩ hx hy hpx hpy hxy,
    hk.symmetry hΩ hx hz (hpx.join_left hxy.symm) (hpz.join_left hyz) hxz]
  obtain ⟨S, hs⟩ := hx
  have h₁ := hp.arm_tendsto hΩ hj hs (hpy.join_right hpz) hpx (hxy.join_right hxz).symm
  have h₂ := hp.arm_tendsto hΩ hy hs hpy hpx hxy.symm
  have h₃ := hk.arm_tendsto hΩ hz hs (hpz.join_left hyz) (hpx.join_left hxy.symm) hxz.symm
  refine tendsto_nhds_unique_of_eventuallyEq h₁ (h₂.add h₃) ?_
  apply Eventually.of_forall
  intro n
  rw [← join_assoc]
  exact change_add hΩ (hs.factor n)
    (((hpx.join_left hxy.symm).join_left hxz.symm).symm.mono (hs.subset n) le_rfl)
    (le_join_left _ _) (le_join_left _ _)

theorem vacuum_cut_chain (hΩ : ‖Ω‖ = 1) : (vacuumGain Ω).cut.Chain where
  split h := Approximable.arm_split h.lb.2.2 hΩ h.lb.2.1 h.ur.2.1 h.ur.2.2
    h.lb.1.symm h.bu.1 h.br.1 h.lu.1 h.lr.1 h.ur.1
  swap h := by
    have : Nontrivial H := ⟨Ω, 0, by intro h; simp [h] at hΩ⟩
    exact Approximable.symmetry (Approximable.join_of_apart h.bu.2.1 h.bu.2.2 h.bu.1)
      hΩ h.lr.2.1 h.lr.2.2 (h.lb.1.join_right h.lu.1).symm
      (h.br.1.join_left h.ur.1) h.lr.1

theorem spatial_cut_chain (hΩ : ‖Ω‖ = 1) : (spatialGain Ω).cut.Chain where
  split h := Approximable.arm_split (spatial_approximable h.lb.2.2) hΩ
    (spatial_approximable h.lb.2.1) (spatial_approximable h.ur.2.1)
    (spatial_approximable h.ur.2.2) h.lb.1.symm h.bu.1 h.br.1 h.lu.1 h.lr.1 h.ur.1
  swap h := by
    have : Nontrivial H := ⟨Ω, 0, by intro h; simp [h] at hΩ⟩
    exact Approximable.symmetry (Approximable.join_of_apart
      (spatial_approximable h.bu.2.1) (spatial_approximable h.bu.2.2) h.bu.1)
      hΩ (spatial_approximable h.lr.2.1) (spatial_approximable h.lr.2.2)
      (h.lb.1.join_right h.lu.1).symm (h.br.1.join_left h.ur.1) h.lr.1

end UniqueCFT.Entropy.PulseWord.Algebra
end
