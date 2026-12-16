module

public import UniqueCFT.Lattice.Loop.ContactLine
import Mathlib.Tactic.Linarith

/-!
A single strip around each radial line misses both wings for the whole
physical range of inner and cap radii. The compact set used for this
bound keeps the two extreme angular hits, including all weak limits.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Real Set Metric UniqueCFT.Geometry

variable {d r R m u : ℝ} {z : ℂ} {A B : Set ℂ}

structure ContactRange (d r : ℝ) : Prop extends Gap d r where
  lower : 1/4 ≤ r
  upper : r ≤ 6
  bound : d ≤ 12

theorem contact_range (hR : R ∈ Icc (1/4 : ℝ) 6) (hr : r ∈ Icc (1/4 : ℝ) 6)
    (hh : r ≤ 2*R) : ContactRange (R+r) r :=
  ⟨⟨by linarith only [hr.1],by linarith only [hh]⟩,hr.1,hr.2,by linarith only [hR.2,hr.2]⟩

private abbrev Witness := (ℝ × ℝ) × ℝ × ℂ

private def witnesses (m : ℝ) : Set Witness :=
  {p | ContactRange p.1.1 p.1.2 ∧ p.2.1 ∈ Icc angleWidth (6*angleWidth) ∧
    p.1.2 ≤ dist p.2.2 (orbit p.1.1 m) ∧
    (dist p.2.2 (orbit p.1.1 (m-p.2.1)) ≤ p.1.2 ∨
      dist p.2.2 (orbit p.1.1 (m+p.2.1)) ≤ p.1.2)}

private theorem compact_witnesses (m : ℝ) : IsCompact (witnesses m) := by
  have hs : IsClosed (witnesses m) := by
    have ho {f : Witness → ℝ} (hf : Continuous f) :
        Continuous (fun p : Witness => orbit p.1.1 (f p)) :=
      (Complex.continuous_ofReal.comp continuous_fst.fst).mul
        (continuous_subtypeVal.comp (Circle.exp.continuous.comp hf))
    have hd {f : Witness → ℝ} (hf : Continuous f) :
        Continuous (fun p : Witness => dist p.2.2 (orbit p.1.1 (f p))) :=
      continuous_snd.snd.dist (ho hf)
    have hr : IsClosed {p : Witness | ContactRange p.1.1 p.1.2} := by
      have he : {p : Witness | ContactRange p.1.1 p.1.2} =
          {p : Witness | 3*p.1.2 ≤ 2*p.1.1} ∩
          {p | p.1.2 ∈ Icc (1/4 : ℝ) 6} ∩ {p | p.1.1 ≤ 12} := by
        ext p
        change ContactRange p.1.1 p.1.2 ↔
          (3*p.1.2 ≤ 2*p.1.1 ∧ p.1.2 ∈ Icc (1/4 : ℝ) 6) ∧ p.1.1 ≤ 12
        exact ⟨fun h => ⟨⟨h.margin,h.lower,h.upper⟩,h.bound⟩,
          fun h => ⟨⟨by linarith only [h.1.2.1],h.1.1⟩,h.1.2.1,h.1.2.2,h.2⟩⟩
      rw [he]
      exact ((isClosed_le (continuous_const.mul continuous_fst.snd)
        (continuous_const.mul continuous_fst.fst)).inter
          (isClosed_Icc.preimage continuous_fst.snd)).inter
            (isClosed_le continuous_fst.fst continuous_const)
    exact hr.inter ((isClosed_Icc.preimage continuous_snd.fst).inter
      ((isClosed_le continuous_fst.snd (hd continuous_const)).inter
      ((isClosed_le (hd (continuous_const.sub continuous_snd.fst)) continuous_fst.snd).union
        (isClosed_le (hd (continuous_const.add continuous_snd.fst)) continuous_fst.snd))))
  apply (((isCompact_Icc (a := (0:ℝ)) (b := 12)).prod
    (isCompact_Icc (a := (1/4:ℝ)) (b := 6))).prod
      ((isCompact_Icc (a := angleWidth) (b := 6*angleWidth)).prod
        (isCompact_closedBall (0 : ℂ) 18))).of_isClosed_subset hs
  rintro ⟨⟨d,r⟩,u,z⟩ ⟨h,hu,_,hz⟩
  refine ⟨⟨⟨h.large.le,h.bound⟩,h.lower,h.upper⟩,hu,?_⟩
  rw [mem_closedBall,dist_zero_right]
  have hn {t : ℝ} (ht : dist z (orbit d t) ≤ r) : ‖z‖ ≤ 18 := by
    have he := dist_triangle z (orbit d t) 0
    rw [dist_zero_right,dist_zero_right,orbit_norm h.large] at he
    linarith only [he,h.bound,h.upper,ht]
  exact hz.elim hn hn

theorem side_margin (m : ℝ) :
    ∃ c > 0, ∀ ⦃d r u : ℝ⦄ ⦃z : ℂ⦄, ContactRange d r → u ∈ Icc angleWidth (6*angleWidth) →
      r ≤ dist z (orbit d m) →
      (dist z (orbit d (m-u)) ≤ r ∨ dist z (orbit d (m+u)) ≤ r) →
        c ≤ |side m z| := by
  let f (p : Witness) := |side m p.2.2|
  have hf : Continuous f := ((side_continuous m).comp continuous_snd.snd).abs
  by_cases hne : (witnesses m).Nonempty
  · obtain ⟨p,⟨h,hu,hm,hz⟩,hp⟩ := (compact_witnesses m).exists_isMinOn hne hf.continuousOn
    have ht := h.signs hu hm
    refine ⟨f p,abs_pos.mpr (hz.elim (fun h => (ht.1 h).ne') (fun h => (ht.2 h).ne)),?_⟩
    exact fun d r u z hd hu hm hz => hp (a := ((d,r),u,z)) ⟨hd,hu,hm,hz⟩
  exact ⟨1,one_pos,fun d r u z hd hu hm hz =>
    (hne ⟨((d,r),u,z),hd,hu,hm,hz⟩).elim⟩

theorem flanks_margin (m : ℝ) :
    ∃ c > 0, ∀ ⦃d r : ℝ⦄ ⦃A B : Set ℂ⦄, ContactRange d r → Flanks d r m A B →
      (∀ z ∈ closure (A \ B), c ≤ side m z) ∧
      (∀ z ∈ closure (B \ A), side m z ≤ -c) := by
  obtain ⟨c,hc,hb⟩ := side_margin m
  refine ⟨c,hc,fun d r A B h f => ⟨?_,?_⟩⟩
  · intro z hz
    obtain ⟨hm,u,hu,ht⟩ := f.first z hz
    simpa only [abs_of_pos (f.positive h.toGap hz)] using hb h hu hm (Or.inl ht)
  intro z hz
  obtain ⟨hm,u,hu,ht⟩ := f.second z hz
  have hx := hb h hu hm (Or.inr ht)
  rw [abs_of_neg (f.negative h.toGap hz)] at hx
  exact le_neg.mpr hx

end UniqueCFT.Entropy.Sweep.ArcLoop
end
