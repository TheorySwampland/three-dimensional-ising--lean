module

public import UniqueCFT.Entropy.WordVacuum
public import UniqueCFT.Entropy.WordJoint

/-!
# Intrinsic conditional information with an arbitrary middle algebra

When the enlarged algebra is obtained by adjoining a commuting arm, the
general transfer hypothesis for arbitrary inclusions is unnecessary.
Symmetry at two finite factors and fixed-side recovery suffice to pass
to full arms, including infinite values.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology TopologicalSpace
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P X Y Z : VonNeumannAlgebra H} {Ω : H}

/-- Recovering an ordinary conditional information on any matrix sequence
needs no hypothesis about channels out of the approximants. -/
theorem FiniteChain.arm_tendsto (hf : FiniteChain Ω) (hΩ : ‖Ω‖ = 1)
    (hx : Approximable X) {S : ℕ → VonNeumannAlgebra H} (hs : Matrices atTop S Y)
    (hpx : Apart P X) (hpy : Apart P Y) (hxy : Apart X Y) :
    Tendsto (fun n => change Ω (S n) P (join P X)) atTop (𝓝 (chargeAt Ω P (join P X) Y)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro r hr
    have he := hr.trans_le (FiniteChain.info_le hf hΩ (adjoins Ω) hx hpx.symm hxy hpy)
    simp only [chargeAt, lt_iSup_iff] at he
    obtain ⟨A, ha, hax, hr⟩ := he
    have hpa := hpx.mono le_rfl hax
    have hay := hxy.mono hax le_rfl
    have ht := (hs.adjoin P Ω).mutual_tendsto hΩ ha (hpa.symm.join_right hay)
    have hh := ENNReal.tendsto_ofReal (ht.sub_const (mutualInfo Ω A P))
    filter_upwards [hh.eventually_const_lt hr] with n hn
    have hps := hpy.mono le_rfl (hs.subset n)
    have has := hay.mono le_rfl (hs.subset n)
    change r < change Ω A P (join P (S n)) at hn
    rw [FiniteChain.swap hf hΩ ha (hs.factor n) has hpa hps] at hn
    apply hn.trans_le
    apply ENNReal.ofReal_mono
    exact sub_le_sub ((hs.factor n).mutual_mono hΩ (join_mono le_rfl hax)
      ((hpy.join_left hxy).symm.mono (hs.subset n) le_rfl)) le_rfl
  · intro r hr
    exact Eventually.of_forall fun n => (change_le (hs.factor n) (hs.subset n) _ _ _).trans_lt hr

theorem Approximable.join_of_apart [SeparableSpace H] [Nontrivial H]
    (hx : Approximable X) (hy : Approximable Y) (hxy : Apart X Y) :
    Approximable (join X Y) := by
  obtain ⟨S, hs⟩ := hx
  obtain ⟨T, ht⟩ := hy
  have hd : Tendsto (fun n : ℕ => (n,n)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro p
    filter_upwards [eventually_ge_atTop p.1, eventually_ge_atTop p.2] with n h₁ h₂
    exact ⟨h₁, h₂⟩
  exact ⟨_, (hs.product ht hxy).comp hd⟩

theorem FiniteChain.arm_split [SeparableSpace H] (hf : FiniteChain Ω) (hΩ : ‖Ω‖ = 1)
    (hx : Approximable X) (hy : Approximable Y) (hz : Approximable Z)
    (hpx : Apart P X) (hpy : Apart P Y) (hpz : Apart P Z)
    (hxy : Apart X Y) (hxz : Apart X Z) (hyz : Apart Y Z) :
    chargeAt Ω P (join P (join Y Z)) X =
      chargeAt Ω P (join P Y) X + chargeAt Ω (join P Y) (join (join P Y) Z) X := by
  have : Nontrivial H := ⟨Ω, 0, by intro h; simp [h] at hΩ⟩
  have hj := hy.join_of_apart hz hyz
  obtain ⟨S, hs⟩ := hx
  have h₁ := FiniteChain.arm_tendsto hf hΩ hj hs
    (hpy.join_right hpz) hpx (hxy.join_right hxz).symm
  have h₂ := FiniteChain.arm_tendsto hf hΩ hy hs hpy hpx hxy.symm
  have h₃ := FiniteChain.arm_tendsto hf hΩ hz hs
    (hpz.join_left hyz) (hpx.join_left hxy.symm) hxz.symm
  refine tendsto_nhds_unique_of_eventuallyEq h₁ (h₂.add h₃) ?_
  apply Eventually.of_forall
  intro n
  rw [← join_assoc]
  exact change_add hΩ (hs.factor n)
    (((hpx.join_left hxy.symm).join_left hxz.symm).symm.mono (hs.subset n) le_rfl)
    (le_join_left _ _) (le_join_left _ _)

/-- The complete cut identity for geometric arms follows already from
the finite-factor chain, independently of the null-wedge comparison. -/
theorem FiniteChain.cut_chain [SeparableSpace H] (hf : FiniteChain Ω) (hΩ : ‖Ω‖ = 1) :
    (spatialGain Ω).cut.Chain where
  split {l b u r} h := by
    have hl := spatial_approximable h.lr.2.1
    have hu := spatial_approximable h.ur.2.1
    have hr := spatial_approximable h.ur.2.2
    have : Nontrivial H := ⟨Ω, 0, by intro he; simp [he] at hΩ⟩
    have hj := hu.join_of_apart hr h.ur.1
    have hsym : (vacuumGain Ω).Symmetric := FiniteChain.symmetric hf hΩ (adjoins Ω)
    have e₁ := hsym hl hj h.lb.1 (h.lu.1.join_right h.lr.1) (h.bu.1.join_right h.br.1)
    have e₂ := hsym hl hu h.lb.1 h.lu.1 h.bu.1
    have e₃ := hsym hl hr (h.lb.1.join_right h.lu.1) h.lr.1 (h.br.1.join_left h.ur.1)
    exact e₁.trans ((FiniteChain.arm_split hf hΩ hl hu hr h.lb.1.symm h.bu.1 h.br.1
      h.lu.1 h.lr.1 h.ur.1).trans (congrArg₂ (· + ·) e₂.symm e₃.symm))
  swap h := FiniteChain.spatial_symmetric hf hΩ (adjoins Ω) h.lr.2.1 h.lr.2.2
    (h.lb.1.join_right h.lu.1) h.lr.1 (h.br.1.join_left h.ur.1)

end UniqueCFT.Entropy.PulseWord.Algebra
end
