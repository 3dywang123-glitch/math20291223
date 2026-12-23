import Lax219221.Constants
import Lax219221.HoleNumbers
import Lax219221.Signatures
import Lax219221.TwoLineSums
import Lax219221Proofs.Dens
import Lax219221Proofs.Row

/-!
# Sums over one direction

`lim_one` gives the upper limit of a sum over all `a ≥ 1` with `t a ≤ K`, where the number of
positions `x` is described by a function `G` of the residue of `a` modulo a power of two.
-/

namespace Lax219221Proofs

open Lax219221.Signatures Lax219221.TwoLineSums
open Lax219221.Constants (p c)
open Lax219221.HoleNumbers (h)
open Finset Filter Topology

/-- Splitting into dyadic classes. -/
theorem sum_dyadic (f : ℕ → ℝ) {R₀ R : ℕ} (h : R₀ ≤ R) :
    ∑ a ∈ range (2 ^ R), f a =
      ∑ r ∈ range R₀, ∑ n ∈ range (2 ^ (R - 1 - r)), f (2 ^ r * (2 * n + 1)) +
        ∑ m ∈ range (2 ^ (R - R₀)), f (2 ^ R₀ * m) := by
  induction R₀ with
  | zero => simp
  | succ R₀ ih =>
    rw [ih (by omega), sum_range_succ, add_assoc]
    congr 1
    obtain ⟨u, hu⟩ : ∃ u, R - R₀ = u + 1 := ⟨R - R₀ - 1, by omega⟩
    rw [hu, pow_succ', sum_range_two_mul, show R - 1 - R₀ = u by omega,
      show R - (R₀ + 1) = u by omega, add_comm]
    congr 1
    exact sum_congr rfl fun m _ => by rw [pow_succ, mul_assoc]

theorem lim_one {t : ℕ} (ht : 0 < t) {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ → Signature → ℕ → ℝ)
    (h : ∀ δ > 0, ∃ R, 1 ≤ R ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ τ, ∃ G : ℕ → ℝ, (∀ j, 0 ≤ G j) ∧
      (∀ K a : ℕ, 0 < a → t * a ≤ K → N K τ a ≤ ((K : ℝ) - t * a + c) * G (a % 2 ^ R)) ∧
      ∑ j ∈ range (2 ^ R), e₂ j * G j ≤ (μ + δ) * 2 ^ R) :
    Lim (fun K τ => ∑ i ∈ range (K / t), ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) * N K τ (i + 1))
      (4 * p / (3 * t) * μ) := by
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  refine Lim.mk' fun ε hε => ?_
  obtain ⟨R, hR, c, hc, hG⟩ := h ε hε
  have hε' : 0 < ε / (μ + 1) := by positivity
  obtain ⟨z, hz⟩ : ∃ z, PQ (Qs z) ≤ 8 / 3 * p + ε / (μ + 1) := by
    obtain ⟨z, hz⟩ := (tendsto_PQ.eventually
      (gt_mem_nhds (show 8 / 3 * p < 8 / 3 * p + ε / (μ + 1) by linarith))).exists
    exact ⟨z, hz.le⟩
  obtain ⟨hP0, hP1⟩ := PQ_bd z
  have hMpos : 0 < 2 ^ R * ∏ q ∈ Qs z, q :=
    Nat.mul_pos (by positivity) (prod_pos fun q hq => (Qs_prime hq).pos)
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ R * ∏ q ∈ Qs z, q := ⟨_, rfl⟩
  rw [← hM] at hMpos
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hMpos
  refine ⟨(μ + ε) * PQ (Qs z) / (2 * t), (μ + ε) * (M * (1 + c) + c), ?_, fun K τ => ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have e : (4 * p / (3 * t) * μ + ε) * (2 * t) = 8 / 3 * p * μ + 2 * ε * t := by field_simp; ring
    rw [e]
    have h1 : μ * (ε / (μ + 1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hz hμ, mul_le_mul_of_nonneg_left hP1 hε.le]
  · obtain ⟨G, hG0, hGN, hGs⟩ := hG τ
    let f : ℤ → ℝ := fun a => e₂ (a % 2 ^ R).toNat * G (a % 2 ^ R).toNat
    have hf : Per (2 ^ R) f := fun x => by simp [f]
    have hf0 : ∀ x, 0 ≤ f x := fun x => mul_nonneg (e₂_bd _).1 (hG0 _)
    have hfa : ∀ a : ℕ, f a = e₂ a * G (a % 2 ^ R) := fun a => by
      have e : ((a : ℤ) % 2 ^ R).toNat = a % 2 ^ R := by
        have : ((a : ℤ) % 2 ^ R) = ((a % 2 ^ R : ℕ) : ℤ) := by push_cast; rfl
        rw [this, Int.toNat_natCast]
      have e' : e₂ (a % 2 ^ R) = e₂ a := by
        unfold e₂; rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
      simp only [f, e, e']
    obtain ⟨per, hav⟩ := hf.sieve (by positivity) (fun q => 1 / (q : ℝ)) (Qs z)
      (fun q hq => Qs_prime hq) fun q hq => Qs_coprime hq R
    rw [← hM] at per hav
    have hav0 : 0 ≤ av (2 ^ R) f := av_nonneg hf0
    have hav' : av (2 ^ R) f ≤ μ + ε := by
      rw [av, div_le_iff₀ (by positivity)]
      push_cast
      refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) hGs
      rw [hfa, Nat.mod_eq_of_lt (mem_range.1 hj)]
    have hc1 : ∀ q ∈ Qs z, 1 / (q : ℝ) ≤ 1 := fun q hq =>
      div_le_one_of_le₀ (by exact_mod_cast (Qs_prime hq).one_lt.le) (by positivity)
    have W0 : ∀ x, 0 ≤ f x * sv (Qs z) (fun q => 1 / (q : ℝ)) x := fun x =>
      mul_nonneg (hf0 x) (sv_nonneg hc1 x)
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have hn : ((K / t : ℕ) : ℝ) * t ≤ K := by exact_mod_cast Nat.div_mul_le_self K t
    have key := lin_sum per hMpos W0 (c₁ := 1) (c₂ := t) (c₃ := c) (s := t) (j := K) (by norm_num)
      ht0.le hc ht0 (by linarith) hK0 hn
    have term : ∀ i ∈ range (K / t), ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) * N K τ (i + 1) ≤
        f (i + 1) * sv (Qs z) (fun q => 1 / (q : ℝ)) (i + 1) * (1 * K - t * (i + 1) + c) := by
      intro i hi
      have h1 : t * (i + 1) ≤ K :=
        (Nat.mul_le_mul_left t (mem_range.1 hi)).trans (Nat.mul_div_le K t)
      have h2 := hGN K (i + 1) (by omega) h1
      have h3 := tot_le (a := i + 1) (by omega) z
      have h4 := hfa (i + 1)
      have h5 : (0 : ℝ) ≤ (K : ℝ) - t * ((i + 1 : ℕ) : ℝ) + c := by
        have : (t : ℝ) * ((i + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast h1
        linarith
      have h6 : (0 : ℝ) ≤ ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) := by positivity
      refine (mul_le_mul_of_nonneg_left h2 h6).trans ?_
      refine (mul_le_mul_of_nonneg_right h3 (mul_nonneg h5 (hG0 _))).trans (le_of_eq ?_)
      push_cast at h4 ⊢
      rw [h4]; ring
    refine (sum_le_sum term).trans (key.trans ?_)
    rw [hav]
    have hPQ : ∏ q ∈ Qs z, (1 - 1 / (q : ℝ) / q) = PQ (Qs z) := rfl
    rw [hPQ]
    have e1 : (1 / (t : ℝ) - t / (2 * (t : ℝ) ^ 2)) = 1 / (2 * t) := by field_simp; norm_num
    rw [e1]
    have b1 : av (2 ^ R) f * PQ (Qs z) ≤ (μ + ε) * PQ (Qs z) := mul_le_mul_of_nonneg_right hav' hP0
    have b2 : av (2 ^ R) f * PQ (Qs z) ≤ μ + ε :=
      b1.trans (mul_le_of_le_one_right (by linarith) hP1)
    have b0 : 0 ≤ av (2 ^ R) f * PQ (Qs z) := mul_nonneg hav0 hP0
    refine add_le_add ?_ ?_
    · have : 0 ≤ 1 / (2 * (t : ℝ)) * (K : ℝ) ^ 2 := by positivity
      calc _ = av (2 ^ R) f * PQ (Qs z) * (1 / (2 * (t : ℝ)) * (K : ℝ) ^ 2) := by ring
        _ ≤ (μ + ε) * PQ (Qs z) * (1 / (2 * (t : ℝ)) * (K : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right b1 this
        _ = _ := by ring
    · have s1 : (1 : ℝ) ≤ √((K : ℝ) + 1) := by rw [Real.one_le_sqrt]; linarith
      have s2 : (K : ℝ) + 1 ≤ ((K : ℝ) + 1) * √((K : ℝ) + 1) := le_mul_of_one_le_right (by linarith) s1
      have s3 : (K : ℝ) / t ≤ K := div_le_self hK0 ht1
      have s4 : (M : ℝ) * (1 * K + c) + c * (K / t) ≤ (M * (1 + c) + c) * ((K : ℝ) + 1) := by
        nlinarith [mul_le_mul_of_nonneg_left s3 hc, mul_nonneg hM0.le hc, mul_nonneg hc hK0,
          mul_nonneg (mul_nonneg hM0.le hc) hK0]
      have s5 : 0 ≤ (M : ℝ) * (1 * K + c) + c * (K / t) := by positivity
      refine (mul_le_mul b2 s4 s5 (by linarith)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left s2 (by positivity)

/-! ### The sums over Euler's function -/

theorem sum_e₂ : ∑ j ∈ range (2 ^ 1), e₂ j * 1 = 3 / 4 * 2 ^ 1 := by
  norm_num [sum_range_succ, e₂]

/-- The number of triangles and parallelograms without further lattice points. -/
theorem lim_phi : Lim (fun K _ => ∑ i ∈ range K, ((i + 1).totient : ℝ) / ((i + 1 : ℕ) : ℝ) *
    ((K : ℝ) - ((i + 1 : ℕ) : ℝ))) p := by
  have := lim_one (t := 1) (by norm_num) (μ := 3 / 4) (by norm_num)
    (fun K _ a => (K : ℝ) - (a : ℝ)) fun δ hδ => ⟨1, le_rfl, 0, le_rfl, fun τ => ⟨fun _ => 1,
      fun _ => zero_le_one, fun K a _ _ => by simp, by rw [sum_e₂]; nlinarith⟩⟩
  refine this.mono (fun K τ => ?_) (le_of_eq (by push_cast; ring))
  rw [Nat.div_one]

end Lax219221Proofs
