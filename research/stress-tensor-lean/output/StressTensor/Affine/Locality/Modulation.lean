module

public import StressTensor.Affine.Locality.Gain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the same smooth partition to an arbitrary bounded scalar
variation. Its profile is a fixed multiplier, while the partition acts
on a constant velocity with first component s. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open MeasureTheory QFTModel.Ising3D UniqueCFT.Observation

variable {ν : CriticalState} {D : Finset Site} {q q' : Setting D}
    {s : ℕ} {l H P α d N C : ℝ} {γ : Site → ℝ}

def Compatible (q q' : Setting D) : Prop :=
  q.b = q'.b ∨ (q.mask = q'.mask ∧ ∀ i ∈ D, q'.b i = q.b i ∨ q'.b i = 0)

theorem compatible_crop (q : Setting D) (E : Finset Site) : Compatible q (q.crop E) :=
  Or.inr ⟨rfl, fun i _ => by by_cases hi : i ∈ E <;> simp [Setting.crop, padded, hi]⟩

theorem Compatible.relay {B : Finset ↥D}
    (h : Compatible q q') (hpos : ∀ i ∈ D, 0 ≤ q.b i)
    (ht : ∀ i ∈ B, i ∈ q.mask ↔ i ∈ q'.mask)
    (he : JointTangent ν q q' 0 γ B C) :
    L2Bound (ν.val.toMeasure.prod (Ward.noise D))
      (spinScore ν q'.b 0 γ q'.mask - spinScore ν q.b 0 γ q.mask) C := by
  obtain ⟨a,T⟩ := q
  obtain ⟨b,U⟩ := q'
  change a = b ∨ (T = U ∧ _) at h
  rcases h with rfl | ⟨rfl, hh⟩
  · exact relay_mask (B := B) (T := T) (U := U) (u := 0) (γ := γ) hpos ht he
  exact relay_crop (B := B) (T := T) (u := 0) (γ := γ) (c := b) hpos hh he

def modulation (s : ℕ) (γ : Site → ℝ) (u : Velocity) (i : Site) : ℝ :=
  γ i * (u i 0 / s)

def seed (s : ℕ) : Velocity := fun _ _ => s

theorem seed_moderate (s : ℕ) (y : Site) : Moderate y s 1 (seed s) := by
  constructor
  · intro j
    simp [seed]
  intro i j k
  simp only [seed, sub_self, abs_zero]
  positivity

theorem modulation_seed (hs : 0 < s) (γ : Site → ℝ) :
    modulation s γ (seed s) = γ := by
  funext i
  rw [modulation, seed, div_self (Nat.cast_ne_zero.mpr hs.ne'), mul_one]

theorem modulation_local {o : Site} {u : Velocity} (hs : 0 < s) (hγ : ∀ i, |γ i| ≤ P)
    (h : Small o s l H u) : LocalGain o s l (P*H) (modulation s γ u) := by
  constructor
  · intro i
    rw [modulation, abs_mul, abs_div, abs_of_pos (Nat.cast_pos.mpr hs : (0:ℝ) < s)]
    exact mul_le_mul (hγ i) ((div_le_iff₀ (Nat.cast_pos.mpr hs)).mpr (h.value i 0))
      (by positivity) ((abs_nonneg _).trans (hγ i))
  intro i hi
  simp [modulation, h.zero i hi]

def scalarMap (ν : CriticalState) (s : ℕ) (γ : Site → ℝ) (q : Setting D) :
    Velocity →ₗ[ℝ] (SpinConfiguration × Ward.Noise D → ℝ) where
  toFun u := spinScore ν q.b 0 (modulation s γ u) q.mask
  map_add' u v := by
    have he : modulation s γ (u+v) = modulation s γ u + modulation s γ v := by
      funext i
      simp [modulation, add_div, mul_add]
    funext z
    rw [he]
    simpa only [zero_add] using! score_add ν D q.b 0 (modulation s γ u) 0 (modulation s γ v)
      (report D q.b q.mask z.1 z.2)
  map_smul' t u := by
    have he : modulation s γ (t • u) = t • modulation s γ u := by
      funext i
      simp only [modulation, Pi.smul_apply, smul_eq_mul]
      ring
    funext z
    rw [he]
    simpa only [smul_zero] using! score_smul ν D q.b 0 (modulation s γ u) t
      (report D q.b q.mask z.1 z.2)

theorem scalarMap_congr (ν : CriticalState) (s : ℕ) (γ : Site → ℝ) (q : Setting D)
    (u v : Velocity) (he : ∀ i ∈ D, q.b i ≠ 0 → u i = v i) :
    scalarMap ν s γ q u = scalarMap ν s γ q v := by
  have hd : direction D q.b 0 (modulation s γ u) = direction D q.b 0 (modulation s γ v) := by
    funext ω
    ext i
    by_cases hi : q.b i.val = 0
    · simp [direction, UniqueCFT.Transfer.record, rawDirection, hi]
    simp only [direction, UniqueCFT.Transfer.record, rawDirection, change, WithLp.ofLp_toLp,
      modulation, he _ i.property hi]
  funext z
  change spinScore _ _ _ _ _ z = spinScore _ _ _ _ _ z
  simp only [spinScore, score, hd]

def gainAction (D : Finset Site) (hs : 0 < s) (hl : l ≤ 1) (hγ : ∀ i, |γ i| ≤ P)
    (h : GainPatch ν s α d l (P*H) N C) :
    Action ν D (ν.val.toMeasure.prod (Ward.noise D)) s α d l H N C where
  run := scalarMap ν s γ
  link := Compatible
  congr := scalarMap_congr ν s γ
  single q hq o _ hu :=
    Coupling.spin_bound (h.single q hq o _ (modulation_local hs hγ hu))
  paired q q' hq hq' hh T p o m hm ht hband hf _ hu :=
    hh.relay hq.2 (fun i hi => (ht i (hband.disjoint hm hs hl hi)).2)
      (h.pair q q' hq hq' T p o m hm ht hband hf _ (modulation_local hs hγ hu))

end StressTensor.Affine.Locality
end
