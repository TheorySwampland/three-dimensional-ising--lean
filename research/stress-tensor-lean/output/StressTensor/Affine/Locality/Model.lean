module

public import StressTensor.Affine.Locality.Modulation
import Mathlib.Tactic.Abel

/-! Common geometric argument for the velocity and the scalar parts.
A model produces the original two-noise score at its specified input,
with the same noise used under restriction. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open MeasureTheory QFTModel.Ising3D UniqueCFT.Observation UniqueCFT.Overlap
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

structure Model (ν : CriticalState) (D : Finset Site) (s : ℕ)
    (α d l H N C : ℝ) (v u : Velocity) (γ : Site → ℝ) where
  act : Action ν D (ν.val.toMeasure.prod (Ward.noise D)) s α d l H N C
  value : ∀ q, act.run q v = spinScore ν q.b u γ q.mask
  mask : ∀ q q', Allowed ν s d q → q.b = q'.b → act.link q q'
  pad : ∀ q, Allowed ν s d q → ∀ E, act.link q (q.crop E)
  interior : ∀ q L, (∀ i, L/4 < (latticeRadius i:ℝ) → u i = 0 ∧ γ i = 0) →
    Interior act q v L

variable {ν : CriticalState} {D E : Finset Site} {s : ℕ} {y : Site}
    {α d l H B K N C L W : ℝ} {γ : Site → ℝ} {u v : Velocity}

def velocityModel (D : Finset Site) (u : Velocity) (h : Scale ν s α d B N l H K C) :
    Model ν D s α d l (H*B) (N+7) C u u 0 where
  act := (raw ν D).action h.patch h.hs h.hl
  value _ := rfl
  mask _ _ hh he := raw_mask hh he
  pad _ hh E := raw_crop hh E
  interior _ L hzero := by
    intro w hw hw'
    have he : w = 0 := by
      funext i
      rcases le_or_gt (latticeRadius i:ℝ) (L/4) with hi | hi
      · exact hw i hi
      exact hw' i (hzero i hi).1
    rw [he, map_zero]

def gainModel (D : Finset Site) (hs : 0 < s) (hl : l ≤ 1) (hγ : ∀ i, |γ i| ≤ B)
    (h : GainPatch ν s α d l (B*(H*1)) (N+7) C) :
    Model ν D s α d l (H*1) (N+7) C (seed s) 0 γ where
  act := gainAction D hs hl hγ h
  value q := by
    change spinScore ν q.b 0 (modulation s γ (seed s)) q.mask = _
    rw [modulation_seed hs]
  mask _ _ _ he := Or.inl he
  pad q _ E := compatible_crop q E
  interior q L hzero := by
    intro w hw _
    have he : modulation s γ w = 0 := by
      funext i
      rcases le_or_gt (latticeRadius i:ℝ) (L/4) with hi | hi
      · simp [modulation, hw i hi]
      simp [modulation, (hzero i hi).2]
    change spinScore ν q.b 0 (modulation s γ w) q.mask = 0
    rw [he]
    funext z
    exact Norm.score_null ν D q.b _

def contrast (ν : CriticalState) (b : Site → ℝ) (T U : Finset ↥D)
    (u : Velocity) (γ : Site → ℝ) :=
  spinScore ν b u γ U - spinScore ν b u γ T

def cropError (ν : CriticalState) (E : Finset Site) (b : Site → ℝ) (T U : Finset ↥D)
    (u : Velocity) (γ : Site → ℝ) :=
  contrast ν b T U u γ - contrast ν (padded E b) T U u γ

variable {b : Site → ℝ} {T U : Finset ↥D}

namespace Model

variable (M : Model ν D s α d l (H*B) (N+7) C v u γ)
    (hs : 0 < s) (hl : l ≤ 1) (hK : 0 < K) (hC : 0 < C) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hp : PartitionAt s l H K) (hv : Moderate y s B v)
    (hup : Dose ν s d b) (hpos : ∀ i ∈ D, 0 ≤ b i)
    (hlo : ∀ i ∈ D, α ≤ varianceScale ν s * b i ^ 2)
    (ht : ∀ i : ↥D, 3 * s < latticeRadius (i.val-y) → (i ∈ T ↔ i ∈ U))

include M hs hl hK hC hB hN hp hv hup hpos hlo ht

theorem crop (hW : (s:ℝ) ≤ W) (hn : W ≤ L) (hD : Window D y L) (he : Window E y W) :
    L2Bound (ν.val.toMeasure.prod (Ward.noise D)) (cropError ν E b T U u γ)
      (total K (factor C (N+7)) * (W/s)^(-N)) := by
  let q : Setting D := ⟨b,U⟩
  let r : Setting D := ⟨b,T⟩
  have hq : Valid ν s α d q := ⟨hup,hpos,hlo⟩
  have hr : Valid ν s α d r := ⟨hup,hpos,hlo⟩
  have hqr : Change q r y s := fun i hi => ⟨rfl, (ht i hi).symm⟩
  have h := layout_crop M.act hW hn hD he hq hr hqr
    (M.pad q hq.allowed E) (M.pad r hr.allowed E)
    (M.mask q r hq.allowed rfl) (M.mask _ _ (hq.allowed.crop E) rfl)
  have hb := h.shrink hs hl hK hC hB hN hp hv
  rw [Action.rectangle_apply, M.value, M.value, M.value, M.value] at hb
  have heq : spinScore ν (padded E b) u γ T - spinScore ν b u γ T -
      (spinScore ν (padded E b) u γ U - spinScore ν b u γ U) = cropError ν E b T U u γ := by
    unfold cropError contrast
    abel
  rw [← heq]
  exact hb

theorem far (hL : (s:ℝ) ≤ L) (hd : Window D 0 L) (hy : L/2 ≤ (latticeRadius y:ℝ))
    (hy' : (latticeRadius y:ℝ) ≤ 16*L)
    (hz : ∀ i, L/4 < (latticeRadius i:ℝ) → u i = 0 ∧ γ i = 0) :
    L2Bound (ν.val.toMeasure.prod (Ward.noise D)) (contrast ν b T U u γ)
      (total K (factor C (N+7)) * (L/s)^(-N)) := by
  let q : Setting D := ⟨b,T⟩
  let r : Setting D := ⟨b,U⟩
  have hq : Valid ν s α d q := ⟨hup,hpos,hlo⟩
  have hr : Allowed ν s d r := ⟨hup,hpos⟩
  have hb := boundary hs hl hK hC hB hN hp hL hd hy hy' hq hr
    (fun i hi => ⟨rfl, ht i hi⟩) (M.mask q r hq.allowed rfl)
    (M.interior q L hz) (M.interior r L hz) hv
  rw [M.value, M.value] at hb
  exact hb

end Model

end StressTensor.Affine.Locality
end
