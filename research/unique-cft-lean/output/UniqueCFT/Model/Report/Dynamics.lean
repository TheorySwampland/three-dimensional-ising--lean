module

public import UniqueCFT.Model.Report.Slot
public import UniqueCFT.Lattice.Report.Radial.Map
public import UniqueCFT.Lattice.Report.Speed.Moment

/-! Actual physical orbits whose observations in a neighborhood of a
given magnetic limit follow one autonomous map on the compact set of
admissible specifications. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open Filter QFTModel.Ising3D Selection
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s n d : ℕ}
    {w : Weight} {a : P.menu.A} {i : P.menu.I} {g : Gain P}
    {x : LawProfile} {V : Set LawProfile} {r : ℝ}

structure Chart (P : Protocol ν p) (n : ℕ) (w : Weight) (a : P.menu.A)
    (i : P.menu.I) (g : Gain P) (V : Set LawProfile) where
  s : ℕ
  orbit : Orbit P s n
  ratio : 1 < n
  follows : ∀ k, orbit.gain k = g _ (orbit.state k)
  uses : orbit.UsesOn ratio i V
  activeGain : Gain P
  agree : ∀ s, ∀ W : Allowed P s, P.applicable (s*n) i →
    magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V → g s W = activeGain s W
  block : BlockMap P n w a i activeGain

namespace Chart

variable (C : Chart P n w a i g V)

def point (k : ℕ) : Space P.menu.A := (C.orbit.state k).radial w a

theorem point_mem (k : ℕ) : C.point k ∈ P.states w a :=
  (C.orbit.state k).mem_states w a

def grid := C.orbit.grid C.ratio

/-- The physical policy may use a different calibration outside the
active neighborhood. Only transitions ending in it enter the map. -/
theorem actual {W : Allowed P s} {Y : Allowed P (s*n)} {hn : 0 < n}
    (h : W.Follows Y hn (g s W)) (hi : Y.slot = i)
    (hv : magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V) :
    W.radial w a ∈ C.block.domain ∧ C.block.step (W.radial w a) = Y.radial w a := by
  have he : P.applicable (s*n) i := Eq.mp (congrArg (P.applicable (s*n)) hi) Y.applies
  rw [C.agree s W he hv] at h
  exact C.block.actual h hi

/-- Every single step of every late confined segment uses the same map. -/
theorem iterate :
    ∃ T : ℝ, ∀ j k, T ≤ C.grid.time j → C.grid.Confined (magneticOrbit ν p) V j (k+1) →
      C.point (j+k) ∈ C.block.domain ∧ C.block.step (C.point (j+k)) = C.point (j+k+1) := by
  obtain ⟨T,hT⟩ := C.uses
  refine ⟨T,fun j k ht hc => ?_⟩
  have h := C.orbit.follows (j+k)
  rw [C.follows] at h
  exact C.actual h (hT j k ht hc) (hc _ (Set.right_mem_Icc.mpr (C.grid.time_le_shift j (k+1))))

/-- The same calibrated history is still valid on any smaller
neighborhood. No fresh choice of the block transition is made. -/
def restrict {U : Set LawProfile} (h : U ⊆ V) : Chart P n w a i g U :=
  { C with
    agree := fun s W hi hv => C.agree s W hi (h hv)
    uses := by
      obtain ⟨T,hT⟩ := C.uses
      exact ⟨T,fun j k ht hc => hT j k ht (fun t hh => h (hc t hh))⟩ }

theorem of_gain {δ : ℝ} (h : P.Ready n δ) (hn : 1 < n)
    (hg : ∀ m, ∀ W : Allowed P m, |g m W / W.referenceGain n - 1| ≤ δ)
    (hc : UpdateControl P n i g) (w : Weight) (a : P.menu.A)
    (hV : ∀ᶠ m : ℕ in atTop, magneticOrbit ν p (Real.log (m:ℝ)) ∈ V → P.applicable m i) :
    Nonempty (Chart P n w a i g V) := by
  obtain ⟨B⟩ := hc.blockMap w a
  obtain ⟨m,j,hj⟩ := P.late.exists
  obtain ⟨O,_,ho,hp⟩ := h.prioritize (Allowed.initial hj) g hg i
  exact ⟨⟨m,O,hn,ho,hp.uses hn hV,g,fun _ _ _ _ => rfl,B⟩⟩

theorem automatic (P : Protocol ν p) (hx : x ∈ clusterSet (magneticOrbit ν p))
    (hr : r < 1/2) (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ (i : P.menu.I) (V : Set LawProfile) (d : ℕ), IsOpen V ∧ x ∈ V ∧ 2 ≤ d ∧
      ∀ᶠ n in atTop, ∃ _ : P.Certified d n, ∀ (w : Weight) (a b : P.menu.A),
        Nonempty (Chart P n w a i (fun _ W => W.automatic d n b) V) := by
  obtain ⟨i,V,ho,hV,hi⟩ := P.local_slot hx
  obtain ⟨d,hd,h⟩ := P.eventually_certified hr hf
  refine ⟨i,V,d,ho,hV,hd,?_⟩
  filter_upwards [eventually_gt_atTop 1,h] with n hn hC
  obtain ⟨C⟩ := hC
  exact ⟨C,fun w a b => of_gain C.ready hn (fun m W => C.close m W b)
    (C.automatic_control b i) w a hi⟩

theorem measured (P : Protocol ν p) (hx : x ∈ clusterSet (magneticOrbit ν p))
    (hr : r < 1/2) (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ (i : P.menu.I) (V : Set LawProfile) (B : ℝ), IsOpen V ∧ x ∈ V ∧ 0 < B ∧
      ∀ᶠ n in atTop, ∃ C : P.Measured n, C.high = B ∧ ∀ (w : Weight) (a : P.menu.A),
        Nonempty (Chart P n w a i (fun _ W => W.secondGain n) V) := by
  obtain ⟨i,V,ho,hV,hi⟩ := P.local_slot hx
  obtain ⟨B,hB,h⟩ := P.eventually_measured hr hf
  refine ⟨i,V,B,ho,hV,hB,?_⟩
  filter_upwards [eventually_gt_atTop 1,h] with n hn hC
  obtain ⟨C,hc⟩ := hC
  have hg : UpdateControl P n i (fun _ W => W.secondGain n) :=
    fun _ hε => C.update_uniform i hε
  exact ⟨C,hc,fun w a => of_gain C.ready hn C.close hg w a hi⟩

end Chart
end UniqueCFT.Report.Radial
end
