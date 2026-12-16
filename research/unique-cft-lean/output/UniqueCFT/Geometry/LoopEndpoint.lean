module

public import UniqueCFT.Geometry.Loop

/-! The measured endpoint of a moving table is compared with one half
of the transferred loop expression. For comparing two endpoint sequences
it suffices that their transferred expressions approach each other. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter
open scoped Topology

/-- Two angular experiments and one common test of the original loop.
The filter l can keep the late-time limit inside the small-angle limit.
The last hypothesis compares the physically averaged half-potential to M. -/
structure LoopTrace {ι : Type*} (l : Filter ι) (M : ι → ℝ) where
  /-- Angular size for the first copy of the repair. -/
  angle : ι → ℝ
  /-- Radius-weighted readings with a common test for both copies. -/
  q : ι → LoopReading
  /-- First repair at this angular size. -/
  first : ι → RepairReading
  /-- Second repair at twice this angular size. -/
  second : ι → RepairReading
  small : Tendsto angle l (𝓝[>] 0)
  repair : RepairTransfer l angle q first
  doubled : RepairTransfer l (fun i => 2 * angle i) q second
  balance : Tendsto (fun i => (q i).balance) l (𝓝 0)
  top : Tendsto (fun i => (q i).top) l (𝓝 0)
  test : Tendsto (fun i => (q i).potential / 2 - M i) l (𝓝 0)

namespace LoopTrace

variable {ι : Type*} {l : Filter ι} {M N : ι → ℝ}

/-- The entropy and integrated pressure combination J* − P after transfer. -/
def observable (h : LoopTrace l M) (i : ι) : ℝ := (h.q i).transfer

/-- The loop formula and the moving-table comparison give the signed
error without any boundedness hypothesis on the absolute endpoint value. -/
theorem error (h : LoopTrace l M) :
    Tendsto (fun i => M i - h.observable i / 2) l (𝓝 0) := by
  have he := endpoint_limit h.small h.repair h.doubled h.balance h.top
  have ht := (he.div_const 2).sub h.test
  rw [zero_div, sub_zero] at ht
  apply ht.congr
  intro i
  unfold observable
  ring

/-- If an absolute value of the transfer is available it determines the endpoint. -/
theorem value (h : LoopTrace l M) {c : ℝ} (hc : Tendsto h.observable l (𝓝 c)) :
    Tendsto M l (𝓝 (c / 2)) := by
  have ht := h.error.add (hc.div_const 2)
  simpa only [zero_add, sub_add_cancel] using ht

/-- Transfer comparison for a pair of endpoints with the same limiting
state. Neither of the individual observables has to converge. -/
theorem difference (h : LoopTrace l M) (h' : LoopTrace l N)
    (he : Tendsto (fun i => h.observable i - h'.observable i) l (𝓝 0)) :
    Tendsto (fun i => M i - N i) l (𝓝 0) := by
  have ht := (h.error.sub h'.error).add (he.div_const 2)
  rw [zero_div, sub_zero, add_zero] at ht
  apply ht.congr
  intro i
  ring

end LoopTrace
end UniqueCFT.Geometry
end
