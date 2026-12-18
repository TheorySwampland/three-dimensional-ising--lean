module

public import StressTensor.Affine.Locality.Evaluation
public import StressTensor.Affine.Locality.Coupling.Single
public import StressTensor.Affine.Locality.Coupling.Mean

/-! Concrete realizations of the two evaluation rules. A coordinate
absent from a restricted box keeps its noise but carries zero signal. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open MeasureTheory QFTModel.Ising3D UniqueCFT.Observation

variable {ν : CriticalState} {D E : Finset Site} {s : ℕ} {d : ℝ} {q q' : Setting D}

def averaged (ν : CriticalState) (D : Finset Site) : Evaluation ν D ν.val.toMeasure where
  run q :=
    { toFun := q.read ν
      map_add' := by
        intro u v
        funext σ
        simpa only [add_zero] using! meanScore_add ν D q.b u 0 v 0 q.mask σ
      map_smul' := by
        intro t u
        funext σ
        simpa only [smul_zero] using! meanScore_smul ν D q.b u 0 t q.mask σ }
  congr q u v h := by
    change q.read ν u = q.read ν v
    funext σ
    simp only [Setting.read, meanScore, score_congr_velocity ν D q.b u v h]
  single _ _ _ h := Coupling.mean_bound h

def raw (ν : CriticalState) (D : Finset Site) :
    Evaluation ν D (ν.val.toMeasure.prod (Ward.noise D)) where
  run q :=
    { toFun := fun u => spinScore ν q.b u 0 q.mask
      map_add' := by
        intro u v
        funext z
        simpa only [add_zero] using! score_add ν D q.b u 0 v 0 (report D q.b q.mask z.1 z.2)
      map_smul' := by
        intro t u
        funext z
        exact Norm.score_scalar ν D q.b t u _ }
  congr q u v h := by
    change spinScore ν q.b u 0 q.mask = spinScore ν q.b v 0 q.mask
    funext z
    simp only [spinScore, score_congr_velocity ν D q.b u v h]
  single _ _ _ h := Coupling.spin_bound h

theorem averaged_bridge (hq : Allowed ν s d q) (hq' : Allowed ν s d q') :
    (averaged ν D).Bridge q q' :=
  fun u B _ he h => Coupling.mean ν B u hq.2 hq'.2
    (fun i hi => (he i hi).1) (fun i hi => (he i hi).2) h

theorem raw_mask (hq : Allowed ν s d q) (he : q.b = q'.b) :
    (raw ν D).Bridge q q' := by
  obtain ⟨b, T⟩ := q
  obtain ⟨c, U⟩ := q'
  change b = c at he
  subst c
  intro u B C hg h
  exact relay_mask (ν := ν) (u := u) (γ := 0) (B := B) (T := T) (U := U)
    hq.2 (fun i hi => (hg i hi).2) h

def Setting.crop (q : Setting D) (E : Finset Site) : Setting D :=
  ⟨padded E q.b, q.mask⟩

theorem raw_crop (hq : Allowed ν s d q) (E : Finset Site) :
    (raw ν D).Bridge q (q.crop E) := by
  intro u B C _ h
  exact relay_crop (ν := ν) (u := u) (γ := 0) (B := B) (T := q.mask)
    (c := padded E q.b) hq.2 (fun i _ => by by_cases hi : i ∈ E <;> simp [padded, hi]) h

theorem Allowed.crop (h : Allowed ν s d q) (E : Finset Site) :
    Allowed ν s d (q.crop E) := by
  constructor
  · intro i
    refine le_trans ?_ (h.1 i)
    by_cases hi : i ∈ E <;> simp [Setting.crop, padded, hi, sq_nonneg]
  intro i hi
  by_cases hj : i ∈ E <;> simp [Setting.crop, padded, hj, h.2 i hi]

theorem Restricts.crop_read {e : Setting E} {h : E ⊆ D} (g : Restricts q e h)
    (ν : CriticalState) (u : Velocity) : (q.crop E).read ν u = e.read ν u := by
  have he : padded E q.b = padded E e.b := by
    funext i
    by_cases hi : i ∈ E
    · simp [padded, hi, (g ⟨i,hi⟩).1]
    simp [padded, hi]
  funext σ
  simp only [Setting.read, Setting.crop, he]
  exact meanScore_pad h ν e.b u 0 (fun i => (g i).2.symm) σ

end StressTensor.Affine.Locality
end
