module

public import UniqueCFT.Conformal.Domain.FutureCone
public import UniqueCFT.Conformal.Modular.Bisognano.Cyclic
public import UniqueCFT.Conformal.Spectrum.Actual
import Mathlib.Tactic.Linarith

/-! Physical diamonds indexed by the lower tip and the time between
tips. In particular, the diamonds exhausting the future cone have lower
tip zero, independently of their radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Future

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter GNS.Spectrum UniqueCFT.Modular

def region (T a : ℝ) : Set (Point 2) :=
  {x | x - T • time ∈ openFutureCone 2 ∧ (T+a) • time - x ∈ openFutureCone 2}

def algebra (R : WightmanFamily 2) (T a : ℝ) := Edge.localAlg R (region T a)

theorem le_future (R : WightmanFamily 2) (a : ℝ) :
    algebra R 0 a ≤ Magnetic.futureAlgebra R := by
  apply Edge.localAlg_mono
  intro x hx
  simpa only [zero_smul,sub_zero] using hx.1

theorem isOpen_cone : IsOpen (openFutureCone 2) := by
  change IsOpen {x : Point 2 | 0 < x 0 ∧ square x < 0}
  have hc : Continuous (fun x : Point 2 => square x) := by
    simp only [square_eq, Fin.sum_univ_two]
    fun_prop
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter (isOpen_lt hc continuous_const)

theorem isOpen_region (T a : ℝ) : IsOpen (region T a) :=
  (isOpen_cone.preimage (continuous_id.sub (continuous_const (y := T • time)))).inter
    (isOpen_cone.preimage ((continuous_const (y := (T+a) • time)).sub continuous_id))

theorem future_time {s : ℝ} (hs : 0 < s) : s • time ∈ openFutureCone 2 := by
  simp [openFutureCone,square_eq,Fin.sum_univ_two,time,hs,sq_pos_of_pos hs]

theorem nonempty (T : ℝ) {a : ℝ} (ha : 0 < a) : (region T a).Nonempty := by
  refine ⟨(T+a/2) • time,?_,?_⟩
  · rw [← sub_smul]
    exact future_time (by linarith only [ha])
  · rw [← sub_smul]
    exact future_time (by linarith only [ha])

theorem eventually_contains {K : Set (Point 2)} (hk : IsCompact K)
    (hs : K ⊆ openFutureCone 2) : ∀ᶠ a in atTop, K ⊆ region 0 a := by
  have hc : Continuous (fun x : Point 2 => speed (-x)) := by unfold speed; fun_prop
  obtain ⟨b,hb⟩ := (hk.image hc).bddAbove
  filter_upwards [eventually_gt_atTop b] with a ha
  intro x hx
  have h : speed (-x) < a := (hb ⟨x,hx,rfl⟩).trans_lt ha
  refine ⟨by simpa only [zero_smul,sub_zero] using hs hx,?_⟩
  rw [zero_add, sub_eq_add_neg, add_comm]
  exact Magnetic.future_of_speed h

theorem cyclic {μ : FieldLaw} {R : WightmanFamily 2} (hR : IsWightmanReconstruction μ R) :
    Cyclic (Magnetic.futureAlgebra R) (GNS.vacuum R) :=
  Bisognano.cyclic_localAlg (Wick.actualPair hR) isOpen_cone ⟨_,future_time zero_lt_one⟩

theorem cyclic_region {μ : FieldLaw} {R : WightmanFamily 2}
    (hR : IsWightmanReconstruction μ R) (T : ℝ) {a : ℝ} (ha : 0 < a) :
    Cyclic (algebra R T a) (GNS.vacuum R) :=
  Bisognano.cyclic_localAlg (Wick.actualPair hR) (isOpen_region T a) (nonempty T ha)

end UniqueCFT.Diamond.Future
end
