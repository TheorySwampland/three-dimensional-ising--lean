module

public import UniqueCFT.Lattice.Report.Response.Block.Bound
public import UniqueCFT.Lattice.Report.Response.Block.Noise
public import UniqueCFT.Lattice.Report.Spin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual finite table of letters, drawn independently given the
spin configuration. Translation of the conditional mean suffices for
the estimate, even if the other components of the kernel vary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

open MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Seam (cell)
open scoped Classical

variable {A : Type*} [Fintype A] {ν : CriticalState} {L : Functional} {s n : ℕ}
    {K : Site → Instrument A} {H : A → ℝ} {f : RealTest} {r : ℝ}

abbrev Index (n : ℕ) := ↥(cell n 0)
abbrev Table (n : ℕ) (A : Type*) := Index n → A

def entries (K : Site → Instrument A) (n : ℕ) : Instrument (Table n A) :=
  Instrument.array fun i : Index n => K i.val

def reading (K : Site → Instrument A) (H : A → ℝ) (σ : SpinConfiguration) :=
  ((K 0).kernel σ).mean H

def Stationary (s : ℕ) (K : Site → Instrument A) (H : A → ℝ) : Prop :=
  ∀ i σ, ((K i).kernel σ).mean H = shiftReading (s • i) (reading K H) σ

def U (n : ℕ) (f : RealTest) (H : A → ℝ) (x : Table n A) :=
  ((n:ℝ)^3)⁻¹ * ∑ i : Index n, weight n f i.val * H (x i)

def tableDefect (ν : CriticalState) (L : Functional) (s n : ℕ) (f : RealTest)
    (K : Site → Instrument A) (H : A → ℝ) (σ : SpinConfiguration) (x : Table n A) :=
  arm ν s / arm ν (s*n) * U n f H x -
    coefficient ν L s (reading K H) * field ν (s*n) f σ

theorem reading_local (hK : (K 0).sites ⊆ box s) (H : A → ℝ) :
    SpinLocal (box s) (reading K H) := ((K 0).mean_local H).mono hK

theorem reading_second (ν : CriticalState) (K : Site → Instrument A)
    (hH : ∀ a, |H a| ≤ 1) :
    (∫ σ, (reading K H σ)^2 ∂ν.val.toMeasure) ≤ (1:ℝ)^2 := by
  apply le_trans _ (show (∫ _ : SpinConfiguration, (1:ℝ)^2 ∂ν.val.toMeasure) ≤ (1:ℝ)^2 by simp)
  refine integral_mono (((K 0).mean_local H).square.integrable _) (integrable_const _) ?_
  intro σ
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _)
    (((K 0).kernel σ).abs_mean_bound hH) 2)

theorem field_local (ν : CriticalState) (hs : 0 < s) (hn : 0 < n)
    (hr : r + 1/(2*n:ℝ) < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r) :
    SpinLocal (panel s n) (field ν (s*n) f) := by
  intro σ τ h
  rw [field_eq ν hs hn hr hf,field_eq ν hs hn hr hf]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun x hx => by simp only [spinValue,h x hx])

theorem table_local (ν : CriticalState) (L : Functional) (hs : 0 < s) (hn : 0 < n)
    (hr : r + 1/(2*n:ℝ) < 1/2) (hf : tsupport ⇑f ⊆ Metric.closedBall 0 r)
    (K : Site → Instrument A) (H : A → ℝ) :
    SpinLocal ((entries K n).sites ∪ panel s n)
      (fun σ => ((entries K n).kernel σ).mean (fun x => (tableDefect ν L s n f K H σ x)^2)) := by
  intro σ τ h
  have he := (entries K n).kernel_eq (σ := σ) (τ := τ)
    (fun _ hi => h _ (Finset.mem_union_left _ hi))
  have ht := field_local ν hs hn hr hf σ τ (fun _ hi => h _ (Finset.mem_union_right _ hi))
  simp only [he,tableDefect,ht]

theorem table_at_spin (ν : CriticalState) (L : Functional) (n : ℕ) (f : RealTest)
    (hk : Stationary s K H) (hH : ∀ a, |H a| ≤ 1) (σ : SpinConfiguration) :
    ((entries K n).kernel σ).mean (fun x => (tableDefect ν L s n f K H σ x)^2) ≤
      (coarseFactor ν s n)^2 * ((n:ℝ)^3 * (2*supBound f)^2) +
        (defect ν L s n f (reading K H) σ)^2 := by
  let p := fun i : Index n => (K i.val).kernel σ
  let w := fun i : Index n => weight n f i.val
  let y := coefficient ν L s (reading K H) * field ν (s*n) f σ
  have h := table_error p w H (B := supBound f) (fun i => weight_le n f _) hH
    (coarseFactor ν s n) y
  have he : ∑ i, w i * (p i).mean H = sample s (cell n 0) (weight n f) (reading K H) σ := by
    have hm (i : Index n) := hk i.val σ
    simp only [w,p,hm,sample]
    exact Finset.sum_coe_sort (cell n 0)
      (fun i => weight n f i * shiftReading (s • i) (reading K H) σ)
  have hcard : (Fintype.card (Index n) : ℝ) = (n:ℝ)^3 := by
    rw [Fintype.card_coe,cell_card,Nat.cast_pow]
  rw [he,hcard] at h
  refine le_trans (le_of_eq ?_) h
  change (Law.array p).mean _ = _
  apply congrArg (Law.array p).mean
  funext x
  change (arm ν s / arm ν (s*n) * (((n:ℝ)^3)⁻¹ * ∑ i, w i * H (x i)) - y)^2 = _
  simp only [coarseFactor,div_eq_mul_inv,mul_inv]
  ring

end UniqueCFT.Report.Response.Block
end
