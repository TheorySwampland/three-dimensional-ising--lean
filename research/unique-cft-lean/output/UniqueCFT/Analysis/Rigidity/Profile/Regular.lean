module

public import UniqueCFT.Analysis.Rigidity.Profile.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The limits of the scaled mixed differences form a continuous
tower of derivatives. At a physical point the data are read at the
lower corner of the mesh cell containing that point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter Metric Set
open scoped Topology

variable {ι V : Type*} [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b : ℕ} {x : Point ι} {g : Data ι V} {U : Set (Point ι)}

def row (b : ℕ) (g : Data ι V) (l : List ι) : Data ι V := fun n => scaled b l n (g n)

def field (b : ℕ) (g : Data ι V) (l : List ι) (x : Point ι) :=
  limUnder atTop (fun n => read b (row b g l) n x)

theorem row_next (b : ℕ) (g : Data ι V) (l : List ι) (i : ι) :
    slope b (row b g l) i = row b g (i::l) := by
  funext n z
  unfold slope row scaled
  rw [←smul_sub,smul_smul,List.length_cons,pow_succ',mul_pow,diff_cons]

structure Regular (b : ℕ) (g : Data ι V) (U : Set (Point ι)) : Prop where
  base : 2 ≤ b
  local_limit : ∀ x ∈ U, ∀ l : List ι, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 x,
    Tendsto (fun n => read b (row b g l) n z) atTop (𝓝 (field b g l z)) ∧
      ‖field b g l z‖ ≤ C ∧ ∀ n, dist (read b (row b g l) n z) (field b g l z) ≤ C*(3/4)^n

namespace Regular
variable (h : Regular b g U)
include h

theorem tendsto (hx : x ∈ U) (l : List ι) :
    Tendsto (fun n => read b (row b g l) n x) atTop (𝓝 (field b g l x)) := by
  obtain ⟨_,_,ha⟩ := h.local_limit x hx l
  exact ha.self_of_nhds.1

theorem bounded (hx : x ∈ U) (l : List ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 x, ∀ n, ‖read b (row b g l) n z‖ ≤ C := by
  obtain ⟨C,hc,ha⟩ := h.local_limit x hx l
  refine ⟨C+C,add_nonneg hc hc,?_⟩
  filter_upwards [ha] with z hz n
  apply (norm_le_norm_sub_add _ (field b g l z)).trans
  rw [←dist_eq_norm]
  exact add_le_add ((hz.2.2 n).trans (mul_le_of_le_one_right hc
    (pow_le_one₀ (by norm_num) (by norm_num)))) hz.2.1

variable [Fintype ι]

theorem continuous (hx : x ∈ U) (l : List ι) : ContinuousAt (field b g l) x := by
  choose c hc h₁ using fun i => h.bounded hx (i::l)
  let C := ∑ i, c i
  have hn : 0 ≤ C := Finset.sum_nonneg fun i _ => hc i
  have hd : ∀ᶠ p in atTop ×ˢ 𝓝 x, ∀ i,
      ‖read b (slope b (row b g l) i) p.1 p.2‖ ≤ C := by
    rw [eventually_all]
    intro i
    filter_upwards [tendsto_snd.eventually (h₁ i)] with p hp
    rw [row_next]
    exact (hp _).trans (Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ i))
  obtain ⟨_,_,ha⟩ := h.local_limit x hx l
  have hh := local_line h.base hn (ha.mono fun _ h' => h'.1) hd
  have hu : Tendsto (fun z => 2*(Fintype.card ι:ℝ)*C*dist z x) (𝓝 x) (𝓝 0) := by
    simpa only [id_eq,dist_self,mul_zero] using (tendsto_id.dist
      (tendsto_const_nhds (x := x)) : Tendsto (fun z => dist z x) (𝓝 x) _).const_mul
        (2*(Fintype.card ι:ℝ)*C)
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (hh.mono fun y hy => (dist_eq_norm _ _).trans_le hy) hu

theorem joint (hx : x ∈ U) (l : List ι) :
    Tendsto (fun p : ℕ × Point ι => read b (row b g l) p.1 p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (field b g l x)) := by
  obtain ⟨C,_,ha⟩ := h.local_limit x hx l
  have hm := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).const_mul C
  rw [mul_zero] at hm
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [tendsto_fst.eventually (hm.eventually_lt_const (half_pos he)),
    tendsto_snd.eventually ha,
    tendsto_snd.eventually (Metric.tendsto_nhds.mp (h.continuous hx l) _ (half_pos he))]
    with p hp hz hu
  exact (dist_triangle _ (field b g l p.2) _).trans_lt
    ((add_lt_add ((hz.2.2 _).trans_lt hp) hu).trans_eq (add_halves ε))

theorem hasFDeriv (hx : x ∈ U) (l : List ι) :
    HasFDerivAt (field b g l) (gradient fun i => field b g (i::l) x) x := by
  obtain ⟨_,_,ha⟩ := h.local_limit x hx l
  refine derivative h.base (ha.mono fun _ h' => h'.1) fun i => ?_
  rw [gradient_axis,row_next]
  exact h.joint hx (i::l)

end Regular
end UniqueCFT.Rigidity.Profile
end
