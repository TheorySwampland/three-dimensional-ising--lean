module

public import UniqueCFT.Conformal.Spectrum.Physical
public import UniqueCFT.Field.Spectrum.ShiftPairing
public import UniqueCFT.Field.Spectrum.TimeShift

/-! The Euclidean transfer matrix is the actual GNS heat semigroup.
An inserted positive Euclidean gap at the plane is a single spectral
packet by OS II. The exponential multiplier on the positive half-line
then fixes its operator independently of the negative-axis cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction Diamond.Domain
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction
open scoped InnerProductSpace FourierTransform Real

variable {n m : ℕ} {t : ℝ} {E : Euclidean 2} {R : WightmanFamily 2}

theorem physical_time_vec (r : ℝ) : r • Diamond.time = timeShiftVec 2 r := by
  ext i
  fin_cases i <;> simp [Diamond.time, timeShiftVec]

theorem time_test_phase (ht : 0 < t) {p : ℝ} (hp : 0 ≤ p) :
    section43PsiZTimeTest t ht p = phase (vertical t) p := by
  rw [section43PsiZTimeTest_apply, SCV.psiZ_eq_exp_of_nonneg hp, phase, frequency, vertical]
  apply congrArg Complex.exp
  push_cast
  ring

theorem timeHeat_packet (R : WightmanFamily 2) (ht : 0 < t) (x : space R) :
    (timeHeat R).T t x =
      packet (timeGroup R Diamond.time) (section43PsiZTimeTest t ht) x :=
  packet_phase (positiveSpectrum R Diamond.time time_future) (z := vertical t)
    (by simpa using ht.le) _ (fun _ hp => time_test_phase ht hp) x

namespace Pair

variable (h : Pair E R)

theorem word_heat_inner (ht : 0 < t) (u : OrderedTest n) (v : OrderedTest (m+1)) :
    ⟪h.word u,h.word (shiftWord ht.le v)⟫_ℂ =
      ⟪h.word u,(timeHeat R).T t (h.word v)⟫_ℂ := by
  obtain ⟨φ,hφ⟩ := matches_exists (orderedSource u)
  obtain ⟨ψ,hψ⟩ := matches_exists (orderedSource v)
  have hs := h.shift_pairing hφ hψ ht
  have he : (orderedSource (shiftWord ht.le v)).f =
      timeShiftSchwartzNPoint (d := 2) t (orderedSource v).f := shiftWord_product ht.le v
  rw [word, word, word, h.inner_ket, source_inner, he, hs, timeHeat_packet,
    ← h.joint_eq_ket hφ, ← h.joint_eq_ket hψ, inner_packet]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall fun r => ?_
  dsimp only
  rw [timeGroup_apply, physical_time_vec, h.translation_time, h.inner_joint]

theorem word_heat (ht : 0 ≤ t) (u : OrderedTest n) :
    h.word (shiftWord ht u) = (timeHeat R).T t (h.word u) := by
  rcases ht.eq_or_lt with hzero | hpos
  · subst t
    have he : shiftWord ht u = u := by
      cases u
      simp [shiftWord, show timeShiftVec 2 0 = 0 by ext i; simp [timeShiftVec]]
    rw [he, (timeHeat R).zero]
  cases n with
  | zero =>
    rw [h.word_zero, h.word_zero]
    exact (heat_vacuum R Diamond.time time_future ht).symm
  | succ k =>
    apply ext_inner_left ℂ
    exact h.total_words.induction
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
      (fun v => h.word_heat_inner hpos v.2 u) (by simp)
      (fun x y hx hy => by rw [inner_add_left, inner_add_left, hx, hy])
      (fun c x hx => by rw [inner_smul_left, inner_smul_left, hx])

end Pair
end UniqueCFT.GNS.Spectrum.Wick
end
