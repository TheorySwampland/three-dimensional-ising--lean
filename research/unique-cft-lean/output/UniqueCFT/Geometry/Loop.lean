module

public import UniqueCFT.Geometry.RepairTorque
public import UniqueCFT.Geometry.RepairElimination

/-! Endpoint balance for a single loop. Both angular experiments use
the same radius test. Neither the bulk pressure nor the uncompensated
normal reading is required to have a finite limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter FourArc
open scoped Topology

/-- Radius-weighted readings for equations (3) and (9)–(11) of the repair.
Here d = R + r and x = R + 2r. Each field may already denote an average
against the same two-radius and cutoff-angle test. -/
structure LoopReading where
  /-- Bulk pressure d Λᵣ. -/
  bulk : ℝ
  /-- Upper sine reading d L_{r|-R}. -/
  upper : ℝ
  /-- Lower sine reading d L_{r|x}. -/
  lower : ℝ
  /-- Interior reference U_{r,R} = d I_{r,R}. -/
  inner : ℝ
  /-- Exterior reference U_{x,R} = 2d I_{x,R}. -/
  outer : ℝ
  /-- Unbounded common pressure d times (P⁰_{R|-r} − P⁰_{r|-R}). -/
  pressure : ℝ
  /-- Sum of disk terms b_R + b_x. -/
  base : ℝ
  /-- Rest of the loop expression J* − P. -/
  transfer : ℝ

/-- The quantity A(x,R) in the endpoint calculation. -/
def LoopReading.potential (q : LoopReading) : ℝ := q.base + 2 * Real.pi * q.outer

/-- Error in the single-loop balance (94). -/
def LoopReading.balance (q : LoopReading) : ℝ :=
  q.base - q.transfer - 2 * Real.pi * (2 * q.bulk - q.upper - q.lower)

/-- Error in replacing the upper contact by its two-wing reference. -/
def LoopReading.top (q : LoopReading) : ℝ := q.upper - q.bulk - q.inner

/-- Residual in (10) before imposing the two torque equations. -/
def LoopReading.defect (q : LoopReading) : ℝ := q.lower - q.bulk + q.inner - q.outer

theorem LoopReading.endpoint_identity (q : LoopReading) :
    q.potential - q.transfer = q.balance - 2 * Real.pi * (q.top + q.defect) := by
  unfold potential balance top defect
  ring

variable {ι : Type*} {l : Filter ι} {a I H : ι → ℝ}
  {q : ι → LoopReading} {m : ι → RepairReading}

/-- Local sine and cosine replacement at an interior joint. Only the
angularly weighted error of the normal component is assumed small. -/
structure WingTransfer (l : Filter ι) (a I H : ι → ℝ) (s : ι → WingReading) : Prop where
  pos : Tendsto (fun i => (s i).pos - I i) l (𝓝 0)
  neg : Tendsto (fun i => (s i).neg - I i) l (𝓝 0)
  pressure : Tendsto (fun i => a i * ((s i).pressure - H i)) l (𝓝 0)

/-- The real and reference torques differ by a vanishing quantity.
The normal-pressure term keeps the lever coefficient exactly. -/
theorem WingTransfer.turn_limit {s : ι → WingReading} (h : WingTransfer l a I H s)
    {j v : ℝ → ℝ} {slope : ℝ} (ha : Tendsto a l (𝓝[>] 0))
    (hj : Tendsto j (𝓝[>] 0) (𝓝 1))
    (hv : Tendsto (fun t => v t / t) (𝓝[>] 0) (𝓝 slope)) (sign : ℝ) :
    Tendsto (fun i => (s i).turn sign (j (a i)) (v (a i)) -
      (sign * I i + v (a i) * H i)) l (𝓝 0) := by
  have hp := (hj.comp ha).neg.mul h.pos
  have hn := ((hj.comp ha).const_add 1).mul h.neg
  have hc := (hv.comp ha).mul h.pressure
  have hh := ((hp.add hn).const_mul sign).add hc
  simp only [mul_zero, add_zero] at hh
  apply hh.congr'
  filter_upwards [ha.eventually self_mem_nhdsWithin] with i (hi : 0 < a i)
  simp only [WingReading.turn, Function.comp_apply]
  field_simp
  ring

/-- Sufficient local inputs for a single angular experiment. The first
and last equations use only one side of the respective junction.
The total torque may include a vanishing error from the rest of the arcs. -/
structure RepairTransfer (l : Filter ι) (a : ι → ℝ) (q : ι → LoopReading)
    (m : ι → RepairReading) : Prop where
  start : Tendsto (fun i => (m i).lower - (q i).lower) l (𝓝 0)
  first : WingTransfer l a (fun i => (q i).inner) (fun i => (q i).pressure) (fun i => (m i).first)
  second : WingTransfer l a (fun i => (q i).inner) (fun i => (q i).pressure) (fun i => (m i).second)
  third : WingTransfer l a (fun i => (q i).inner) (fun i => (q i).pressure) (fun i => (m i).third)
  finish : Tendsto (fun i => (m i).exit - (q i).outer) l (𝓝 0)
  torque : Tendsto (fun i => (m i).torque (a i) (q i).bulk) l (𝓝 0)

/-- The three signs alternate in the sine terms and agree in the normal
term. This is the one-table limit in (9). -/
theorem RepairTransfer.balance (h : RepairTransfer l a q m)
    (ha : Tendsto a l (𝓝[>] 0)) :
    Tendsto (fun i => (q i).defect + coefficient (a i) * (q i).pressure) l (𝓝 0) := by
  have h₁ := h.first.turn_limit ha height₁_limit lever₁_slope 1
  have h₂ := h.second.turn_limit ha height₂_limit lever₂_slope (-1)
  have h₃ := h.third.turn_limit ha height₃_limit lever₃_slope 1
  have ht := h.torque.sub ((((h.start.add h₁).add h₂).add h₃).sub h.finish)
  simp only [add_zero, sub_zero] at ht
  apply ht.congr
  intro i
  simp only [RepairReading.torque, LoopReading.defect, coefficient]
  ring

/-- Two repairs sharing the same reference readings give (10). -/
theorem defect_limit {m' : ι → RepairReading} (ha : Tendsto a l (𝓝[>] 0))
    (h : RepairTransfer l a q m) (h' : RepairTransfer l (fun i => 2 * a i) q m') :
    Tendsto (fun i => (q i).defect) l (𝓝 0) :=
  eliminate_pressure (D := fun i => (q i).defect) (H := fun i => (q i).pressure)
    ha (h.balance ha) (h'.balance (double_tendsto.comp ha))

/-- The endpoint formula (11), using only the balance of the original
loop, its upper contact transfer, and the two angular repair measurements. -/
theorem endpoint_limit {m' : ι → RepairReading} (ha : Tendsto a l (𝓝[>] 0))
    (h : RepairTransfer l a q m) (h' : RepairTransfer l (fun i => 2 * a i) q m')
    (hb : Tendsto (fun i => (q i).balance) l (𝓝 0))
    (ht : Tendsto (fun i => (q i).top) l (𝓝 0)) :
    Tendsto (fun i => (q i).potential - (q i).transfer) l (𝓝 0) := by
  have hl := hb.sub ((ht.add (defect_limit ha h h')).const_mul (2 * Real.pi))
  simp only [add_zero, mul_zero, sub_zero] at hl
  exact hl.congr fun i => (q i).endpoint_identity.symm

end UniqueCFT.Geometry
end
