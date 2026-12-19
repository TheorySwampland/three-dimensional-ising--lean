module

public import StressTensor.IsingIII.DoubleCone.Prefix.Wick
public import StressTensor.IsingIII.RealTime.Detection.Single.Product
public import StressTensor.IsingIII.RealTime.Word.Right
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Chain

/-! The common cut at time zero glues the magnetic bra to the real ray.
The reversed magnetic prefix exchanges the two positive widths. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Prefix

open Filter Set QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open StressTensor.IsingIII.OPE.Buffered.Magnetic (Ordered vector)
open StressTensor.IsingIII.RealTime (Source)
open StressTensor.IsingIII.RealTime.Tube (PointC realPoint imagPart wickPoint)
open ComplexChart (wick)
open scoped InnerProductSpace Topology ContDiff

variable {l n k m : ℕ} {Y : Config 2 l} {X : Config 2 n} {z : ComplexConfig 2 n}
    {ν : CriticalState} {ζ : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {p : NormalizationTest}
    {hσ : IsMagneticCFTLimit ν ζ μ R Δ} {ha : IsVanishingMesh a}

open RealTime.Chain (Between)
open RealTime.Detection.Single (exists_zero_cut reverse_inner)
open UniqueCFT.Diamond.Domain.Magnetic.Plane (foot join join_zero foot_join)
open RealTime.Kernel (delay Gaps)

variable {b : Fin (l+1) → ℝ} {d s t : Fin n → ℝ}

def leftPos (Y : Config 2 l) (i : Fin l) : Point 2 := join 0 (foot (Y i.rev))
def leftTime (Y : Config 2 l) (i : Fin l) : ℝ := -Y i.rev 0
def before (Y : Config 2 l) (b : Fin (l+1) → ℝ) (i : Fin l) : ℝ := b i.rev.succ - Y i.rev 0
def after (Y : Config 2 l) (b : Fin (l+1) → ℝ) (i : Fin l) : ℝ := Y i.rev 0 - b i.rev.castSucc

theorem append_positive {u : Fin l → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < s i) :
    ∀ i, 0 < Fin.append u s i := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · simpa only [Fin.append_left] using hu i
  · simpa only [Fin.append_right] using hv i

theorem left_wick (Y : Config 2 l) (i : Fin l) :
    wick (negative Y i) = realPoint (leftPos Y i) + delay (leftTime Y i) := by
  have hf : foot (negative Y i) = foot (Y i.rev) := by
    funext j
    fin_cases j <;> rfl
  rw [← wickPoint_eq, RealTime.Tube.wickPoint_split, hf, negative_time]
  rfl

theorem attach_lift (Y : Config 2 l) (X : Config 2 n) (d : Fin n → ℝ) :
    attach Y (RealTime.Word.lift X d) =
      RealTime.Word.lift (Fin.append (leftPos Y) X) (Fin.append (leftTime Y) d) := by
  funext i
  induction i using Fin.addCases <;>
    simp only [attach, RealTime.Word.lift, Fin.append_left, Fin.append_right, Function.comp_apply,
      left_wick]

theorem combined_gaps (Y : Config 2 l) (hb : b 0 = 0)
    (h₀ : ∀ i : Fin n, i.val = 0 → s i = d i)
    (hg : ∀ i : Fin n, ∀ hi : i.val+1 < n, t i + s ⟨i.val+1,hi⟩ = d ⟨i.val+1,hi⟩ - d i) :
    ∀ i : Fin (l+n), ∀ hi : i.val+1 < l+n,
      Fin.append (after Y b) t i + Fin.append (before Y b) s ⟨i.val+1,hi⟩ =
        Fin.append (leftTime Y) d ⟨i.val+1,hi⟩ - Fin.append (leftTime Y) d i := by
  intro i hi
  refine adjacent (P := fun i j =>
    Fin.append (after Y b) t i + Fin.append (before Y b) s j =
      Fin.append (leftTime Y) d j - Fin.append (leftTime Y) d i) ?_ ?_ ?_ i ⟨i.val+1,hi⟩ rfl
  · intro u v huv
    have he : v.rev.succ = u.rev.castSucc := by
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_rev]
      omega
    simp only [Fin.append_left, after, before, leftTime, he]
    ring
  · intro u v huv
    have h : u.val + 1 < n := huv.symm ▸ v.isLt
    have hm : (⟨u.val+1,h⟩ : Fin n) = v := Fin.ext huv
    simpa only [Fin.append_right, hm] using hg u h
  · intro u v hu hv
    have he : u.rev.castSucc = 0 := by
      apply Fin.ext
      simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_rev]
      omega
    simp only [Fin.append_left, Fin.append_right, after, leftTime, he, hb, h₀ v hv]
    ring

theorem gaps_lift (Y : Config 2 l) (hb : b 0 = 0)
    (h₀ : ∀ i : Fin n, i.val = 0 → s i = d i)
    (hg : ∀ i : Fin n, ∀ hi : i.val+1 < n, t i + s ⟨i.val+1,hi⟩ = d ⟨i.val+1,hi⟩ - d i)
    (X : Config 2 n) :
    Gaps (Fin.append (leftPos Y) X) (Fin.append (before Y b) s) (Fin.append (after Y b) t)
      (attach Y (RealTime.Word.lift X d)) := by
  rw [attach_lift]
  intro i hi
  rw [combined_gaps Y hb h₀ hg i hi, RealTime.Tube.realPoint_sub, RealTime.Kernel.delay_sub,
    RealTime.Word.lift, RealTime.Word.lift, add_sub_add_comm]

theorem ray_cuts (hd : ∀ i, 0 < d i) (hm : StrictMono d) :
    ∃ s t : Fin n → ℝ, (∀ i, 0 < s i) ∧ (∀ i, 0 < t i) ∧
      (∀ i : Fin n, i.val = 0 → s i = d i) ∧
      ∀ i : Fin n, ∀ hi : i.val+1 < n, t i + s ⟨i.val+1,hi⟩ = d ⟨i.val+1,hi⟩ - d i := by
  obtain ⟨r, hr, hz⟩ := exists_zero_cut (fun i => ![d i, 0, 0]) hm hd
  refine ⟨fun i => d i - r i.castSucc, fun i => r i.succ - d i,
    fun i => sub_pos.mpr (hr i).1, fun i => sub_pos.mpr (hr i).2, ?_, ?_⟩
  · intro i hi
    dsimp only
    rw [show i.castSucc = 0 from Fin.ext hi, hz, sub_zero]
  · intro i hi
    dsimp only
    rw [show (⟨i.val+1,hi⟩ : Fin n).castSucc = i.succ from rfl]
    ring

#check @append_positive
#print axioms append_positive
#check @left_wick
#print axioms left_wick
#check @attach_lift
#print axioms attach_lift
#check @combined_gaps
#print axioms combined_gaps
#check @gaps_lift
#print axioms gaps_lift
#check @ray_cuts
#print axioms ray_cuts

end StressTensor.IsingIII.DoubleCone.Prefix
end
