module

public import UniqueCFT.Entropy.FiniteArm.Physical
public import UniqueCFT.Entropy.Pulse.Extension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A finite positive step suffices for the opening and replacement laws.
Each flat pad of m steps is charged at most m times the cost of the
first pad. No derivative of the contact at zero is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.FiniteArm

open Geometry.Wedge Geometry.Pulse Pulse PulseWord PulseWord.Algebra Sweep
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R h τ k : ℝ}

structure FiniteContact (N : Net H) (Ω : H) (R : ℝ) : Prop where
  law : Law (netContact Ω (planeNet N) R)
  finite : ∀ a b : ℝ, 0 < a → 0 < b → cutContact Ω (planeNet N) R 0 a b ≠ ⊤

theorem FiniteContact.flat (a : FiniteContact N Ω R) (hh : 0 < h)
    (hu : (spatialGain Ω).cut.Realizes (full N Ω R h τ k)) (m n : ℕ) :
    full N Ω R h τ k (Path.flats m) (Path.flats n) ≤ ENNReal.ofReal
      (armLimit (netContact Ω (planeNet N) R) (4*h) * m) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [show Path.flats 0 = [] from rfl,hu.nil_left]
    exact zero_le
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [show Path.flats 0 = [] from rfl,hu.nil_right]
    exact zero_le
  have h₁ : 0 < 4 * (m : ℝ) * h := by positivity
  have h₂ : 0 < 4 * (n : ℝ) * h := by positivity
  have h₃ : 0 < 4*h := by positivity
  have h₄ : 4*h ≤ 4*(m : ℝ)*h := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hm') hh.le
  have hs := a.law.ratio_antitone h₃ h₁ h₄
  rw [div_le_div_iff₀ h₁ h₃] at hs
  have hb := (a.law.le_limit h₁.le h₂.le).trans
    (le_of_mul_le_mul_right (by linarith only [hs]) h₃ :
      armLimit (netContact Ω (planeNet N) R) (4*(m:ℝ)*h) ≤
        armLimit (netContact Ω (planeNet N) R) (4*h) * m)
  rw [netContact_eq _ _ _ h₁ h₂] at hb
  have he := (ENNReal.ofReal_toReal (a.finite _ _ h₁ h₂)).symm.le.trans
    (ENNReal.ofReal_le_ofReal hb)
  rw [full,pathArm_flats,pathArm_flats]
  rwa [cutContact_zero] at he

variable [TopologicalSpace.SeparableSpace H]
    {u : Frames N Ω h τ k} {c : DiskSeam u R} {V : RailMotion N Ω R}
    {s : Speed R h τ k} {d : RailSchedule N Ω R} {v : Vacuum Ω}
    (a : FiniteContact N Ω R) (hp : Stages c V s d v)
    (hr : (spatialGain Ω).Represents Ω)
    (hg : Gluing N R h τ k) (hd : TubeDuality N s)

include a hp hr hg hd

theorem FiniteContact.full_finite (p q : Path) : full N Ω R h τ k p q ≠ ⊤ := by
  have hu : (spatialGain Ω).cut.Realizes (full N Ω R h τ k) := c.cuts.realizes v
  refine ne_top_of_le_ne_top ?_ (Path.balanced_le hu (v.chain.cut_chain v.symmetric) p q)
  exact hp.pair_finite hr hg hd (Path.balanced_flat p) (Path.balanced_flat q)
    (Path.straight_flats _) (Path.straight_flats _)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (a.flat s.step hu _ _))

theorem FiniteContact.synchronized : Synchronized c V s d v := by
  have he := a.full_finite hp hr hg hd
  have ha : Approximable (N.alg ∅) := by
    have h := spatial_approximable (c.cuts.test_left [])
    rwa [pathArm_nil] at h
  let z := EmptyTest.of_net N ha
  intro p q hpq l r l' r' hw hw'
  obtain ⟨A,B,hA,hB,x,y,hxy⟩ := hp hpq l r l' r' hw hw'
  have hi : finiteLoss (x.placement d v) (y.placement d v) (x.first,y.first) :=
    ⟨(x.first_finite hr hg hd hw).mpr ⟨he _ _,he _ _⟩,
      (y.first_finite hr hg hd hw').mpr ⟨he _ _,he _ _⟩⟩
  exact ⟨A,B,hA,hB,x,y,LocalAlterations.of_chain (hxy.exact_steps v z
    (c.station V l p r).initial (c.station V l' p r').initial hi)⟩

theorem FiniteContact.extension
    (hc : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Path, Path.Straight w →
      |(d.scale v s).signed w| ≤ C * (1 + w.length : ℝ)) :
    Extension N Ω R h τ k := by
  obtain ⟨C,hC,hc⟩ := hc
  let B := armLimit (netContact Ω (planeNet N) R) (4*h)
  have hh := s.step
  have hB : 0 ≤ B := a.law.limit_nonneg (by positivity)
  have hu : (spatialGain Ω).cut.Realizes (full N Ω R h τ k) := c.cuts.realizes v
  have he := a.full_finite hp hr hg hd
  let D := fun p q => (full N Ω R h τ k p q).toReal
  have hm : MergeLaw D := v.chain.mergeLaw v.symmetric hu he
  have hs : Synchronized c V s d v := a.synchronized hp hr hg hd
  have ho : Path.Openings (spatialGain Ω) D (d.scale v s).signed :=
    Insertions.openings (hs.insertions hr hg he hd) c.cuts v he
  have hl : Path.Local (Path.net D (d.scale v s).signed) :=
    by
      intro _ _ hpq
      exact Path.Openings.local ho v.chain v.dual hm hpq
  have hflat (m n : ℕ) : D (Path.flats m) (Path.flats n) ≤ B*(m : ℝ) := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (a.flat hh hu m n)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  refine ⟨4*B + 11*C,by positivity,fun p i => ?_⟩
  have bound := hl.balanced_bound hm (d.scale v s).flat_zero hB hflat hc p [i]
  refine (Path.balanced_le hu (v.chain.cut_chain v.symmetric) p [i]).trans
    ((ENNReal.ofReal_toReal (he _ _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (bound.trans ?_)))
  rw [List.length_singleton,Nat.cast_one]
  linarith only [mul_nonneg hC (Nat.cast_nonneg (α := ℝ) p.length),hB]

end UniqueCFT.Entropy.FiniteArm
end
