module

public import UniqueCFT.Entropy.Pulse.Charge

/-!
# Continuity from above for one added piece

A fixed matrix inside the added piece sees an ordinary finite-side
limit. The unobserved residual is bounded by its cost on the largest
testing algebra. Adding the observed cost there before passing to the
limit avoids subtraction and gives a uniform estimate.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {C P Q X Y F E : VonNeumannAlgebra H}
    {Z : ℕ → VonNeumannAlgebra H}

theorem Vacuum.charge_factor (v : Vacuum Ω) (hf : Factor F) (ha : Approximable X)
    (hcf : Apart C F) (hcx : Apart C X) (hfx : Apart F X) :
    chargeAt Ω C (join C F) X = change Ω F C (join C X) := by
  have h : chargeAt Ω C (join C F) X = chargeAt Ω C (join C X) F :=
    FiniteChain.symmetric v.finite v.unit (adjoins Ω) hf.approximable ha hcf.symm hfx hcx
  exact h.trans (v.recovery.factor_charge hf (le_join_left _ _) (hcf.join_left hfx.symm))

theorem Vacuum.charge_pair_le (v : Vacuum Ω) (hf : Factor F) (ha : Approximable X)
    (hb : Approximable Y) (hcf : Apart C F) (hy : Apart Q Y)
    (hsub : X ≤ Y) (hjoin : join C F ≤ Q) :
    chargeAt Ω C Q X + change Ω F C (join C Y) ≤
      change Ω F C (join C X) + chargeAt Ω C Q Y := by
  have hc := hy.mono ((le_join_left _ _).trans hjoin) le_rfl
  have he := hy.mono ((le_join_right _ _).trans hjoin) le_rfl
  rw [v.charge_inclusion (le_join_left C F) hjoin (hy.mono le_rfl hsub) ha,
    v.charge_inclusion (le_join_left C F) hjoin hy hb,
    v.charge_factor hf ha hcf (hc.mono le_rfl hsub) (he.mono le_rfl hsub),
    v.charge_factor hf hb hcf hc he, add_assoc, add_comm (chargeAt Ω (join C F) Q X)]
  exact add_le_add le_rfl (add_le_add le_rfl (chargeAt_mono _ _ _ hsub))

theorem Vacuum.charge_tendsto_added (v : Vacuum Ω) (he : Approximable E)
    (ha : Approximable X) (hb : Approximable Y) (hz : ∀ n, Approximable (Z n))
    (hce : Apart C E) (hy : Apart (join C E) Y) (hxy : X ≤ Y)
    (hl : ∀ n, X ≤ Z n) (hu : ∀ n, Z n ≤ Y)
    (hmax : chargeAt Ω C (join C E) Y ≠ ⊤)
    (ht : ∀ F, Factor F → F ≤ E → Tendsto (fun n => mutualInfo Ω F (join C (Z n)))
      atTop (𝓝 (mutualInfo Ω F (join C X)))) :
    Tendsto (fun n => chargeAt Ω C (join C E) (Z n)) atTop (𝓝 (chargeAt Ω C (join C E) X)) := by
  have hc := hy.mono (le_join_left _ _) le_rfl
  have heu := hy.mono (le_join_right _ _) le_rfl
  have heq : chargeAt Ω C (join C E) Y = chargeAt Ω C (join C Y) E :=
    FiniteChain.symmetric v.finite v.unit (adjoins Ω) he hb hce.symm heu hc
  obtain ⟨S,hS⟩ := he
  have hlim := Transfers.tendsto (v.recovery.single hS) hS (le_join_left C Y)
    (hce.join_left heu.symm)
  rw [← heq] at hlim
  refine tendsto_order.mpr ⟨fun r hr => Eventually.of_forall fun n =>
    hr.trans_le (chargeAt_mono _ _ _ (hl n)), ?_⟩
  intro r hr
  by_contra hn
  have hfr : ∃ᶠ n in atTop, r ≤ chargeAt Ω C (join C E) (Z n) :=
    (not_eventually.mp hn).mono fun _ => le_of_not_gt
  apply hr.not_ge
  apply (ENNReal.add_le_add_iff_right hmax).mp
  apply le_of_tendsto (hlim.const_add r)
  refine Eventually.of_forall fun i => ?_
  have hi := hS.factor i
  have hs := hS.subset i
  have hj := join_mono (le_refl C) hs
  have ht' := ENNReal.tendsto_ofReal ((ht _ hi hs).sub_const (mutualInfo Ω (S i) C))
  have hh : change Ω (S i) C (join C X) ≤ chargeAt Ω C (join C E) X := by
    rw [← v.charge_factor hi ha (hce.mono le_rfl hs) (hc.mono le_rfl hxy)
      (heu.mono hs hxy), v.charge_inclusion (le_join_left C (S i)) hj
        (hy.mono le_rfl hxy) ha]
    exact le_add_right le_rfl
  refine le_trans ?_ (add_le_add hh le_rfl)
  apply ge_of_tendsto_of_frequently (ht'.add_const (chargeAt Ω C (join C E) Y))
  exact hfr.mono fun n hn => (add_le_add hn le_rfl).trans
    (v.charge_pair_le hi (hz n) hb (hce.mono le_rfl hs) hy (hu n) hj)

theorem Vacuum.charge_tendsto_interval (v : Vacuum Ω) (hcp : C ≤ P) (hpq : P ≤ Q)
    (hx : Apart Q X) (ha : Approximable X) (hz : ∀ n, Approximable (Z n))
    (hl : ∀ n, X ≤ Z n) (hq : ∀ n, Apart Q (Z n))
    (hf : chargeAt Ω C Q X ≠ ⊤)
    (ht : Tendsto (fun n => chargeAt Ω C Q (Z n)) atTop (𝓝 (chargeAt Ω C Q X))) :
    Tendsto (fun n => chargeAt Ω P Q (Z n)) atTop (𝓝 (chargeAt Ω P Q X)) := by
  have h := v.charge_inclusion hcp hpq hx ha
  rw [h] at hf ht
  refine tendsto_order.mpr ⟨fun r hr => Eventually.of_forall fun n =>
    hr.trans_le (chargeAt_mono _ _ _ (hl n)), ?_⟩
  intro r hr
  have hm := (ENNReal.add_lt_add_iff_left (ENNReal.add_ne_top.mp hf).1).mpr hr
  refine (ht.eventually_lt_const hm).mono fun n hn => ?_
  rw [v.charge_inclusion hcp hpq (hq n) (hz n)] at hn
  exact lt_of_not_ge fun hle => hn.not_ge (add_le_add (chargeAt_mono _ _ _ (hl n)) hle)

end UniqueCFT.Entropy.PulseWord.Algebra
end
