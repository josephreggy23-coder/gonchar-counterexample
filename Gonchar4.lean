import Mathlib
/-! Gonchar polynomials, Brauchart-Dragnev-Saff-van de Woestijne, Acta Math. Hungar. 137 (2012), Conjecture 4
(arXiv:1103.3086): "The zeros of G(d; z) in A2 are located on a curve which is convex from the left."
We prove: for d = 14 the zeros in A2 lie on the boundary of NO closed convex set (so on no convex curve). -/
set_option maxRecDepth 20000
set_option exponentiation.threshold 1000
open Polynomial
def G (d : ℕ) (z : ℂ) : ℂ := ((z-1)^d - z - 1) * z^(d-1) + (z-1)^d
def A2 : Set ℂ := {z | ‖z‖ < 1 ∧ ‖z-1‖ < 1}

noncomputable def P : ℂ[X] := ((X-1)^14 - X - 1) * X^13 + (X-1)^14
lemma P_eval (z : ℂ) : P.eval z = G 14 z := by simp [P, G]
lemma P_nd : P.natDegree = 27 := by unfold P; compute_degree!
lemma P_monic : P.Monic := by
  unfold Polynomial.Monic Polynomial.leadingCoeff; rw [P_nd]; unfold P; compute_degree!

lemma near_root (z0 : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (h : ‖P.eval z0‖ < ρ^27) :
    ∃ r, P.eval r = 0 ∧ ‖r - z0‖ < ρ := by
  by_contra hc
  push Not at hc
  have hs : P.Splits := IsAlgClosed.splits P
  have hcard : Multiset.card P.roots = 27 := by rw [← hs.natDegree_eq_card_roots, P_nd]
  have hP : P = (P.roots.map (fun a => X - C a)).prod := by
    have := hs.eq_prod_roots
    rw [P_monic.leadingCoeff, C_1, one_mul] at this
    exact this
  have key : ∀ s : Multiset ℂ, (∀ a ∈ s, ρ ≤ ‖a - z0‖) →
      ρ^(Multiset.card s) ≤ ‖((s.map (fun a => X - C a)).prod : ℂ[X]).eval z0‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs'
      have h1 := hs' a (Multiset.mem_cons_self a s)
      have h2 := ih (fun b hb => hs' b (Multiset.mem_cons_of_mem hb))
      rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, norm_mul, Multiset.card_cons, pow_succ, mul_comm]
      have : ‖(X - C a : ℂ[X]).eval z0‖ = ‖a - z0‖ := by simp [norm_sub_rev]
      rw [this]
      exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
  have hne : P ≠ 0 := P_monic.ne_zero
  have := key P.roots (fun a ha => hc a (by simpa [IsRoot] using (mem_roots hne).1 ha))
  rw [← hP, hcard] at this
  linarith

abbrev M : ℤ := 10^200
def H (w : GaussianInt) : GaussianInt :=
  ((w-⟨M,0⟩)^14 - (w+⟨M,0⟩)*⟨M,0⟩^13) * w^13 + (w-⟨M,0⟩)^14*⟨M,0⟩^13
def ok (w : GaussianInt) : Prop :=
  ((H w).re^2 + (H w).im^2) * 10^324 < M^54
instance (w) : Decidable (ok w) := inferInstanceAs (Decidable (_ < _))

lemma root_of_ok (a b : ℤ) (h : ok ⟨a,b⟩) : ∃ r : ℂ, G 14 r = 0 ∧
    |r.re - (a:ℝ)/10^200| < 1/10^6 ∧ |r.im - (b:ℝ)/10^200| < 1/10^6 := by
  set z0 : ℂ := ⟨(a:ℝ)/10^200, (b:ℝ)/10^200⟩ with hz0
  have hM : GaussianInt.toComplex ⟨M,0⟩ = ((M:ℤ):ℂ) := by
    rw [GaussianInt.toComplex_def]; simp
  have hMr : ((M:ℤ):ℝ) = 10^200 := by norm_num [M]
  have hw : GaussianInt.toComplex ⟨a,b⟩ = ((M:ℤ):ℂ) * z0 := by
    apply Complex.ext
    · rw [← GaussianInt.intCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, hMr]
      simp only [hz0]; field_simp; ring
    · rw [← GaussianInt.intCast_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, hMr]
      simp only [hz0]; field_simp; ring
  have hH : GaussianInt.toComplex (H ⟨a,b⟩) = ((M:ℤ):ℂ)^27 * P.eval z0 := by
    rw [P_eval]
    unfold H G
    simp only [map_add, map_sub, map_mul, map_pow, hM, hw]
    generalize ((M:ℤ):ℂ) = m
    rw [show m * z0 - m = m * (z0-1) by ring]
    simp only [mul_pow]
    generalize (z0-1)^14 = y
    ring
  have hn : ‖P.eval z0‖ < (1/10^6 : ℝ)^27 := by
    have e := congrArg (fun x => ‖x‖^2) hH
    simp only [norm_mul, norm_pow, Complex.norm_intCast] at e
    have e2 : ‖GaussianInt.toComplex (H ⟨a,b⟩)‖^2 = (((H ⟨a,b⟩).re^2 + (H ⟨a,b⟩).im^2 : ℤ) : ℝ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
      push_cast; ring
    rw [e2] at e
    have h' : ((((H ⟨a,b⟩).re^2 + (H ⟨a,b⟩).im^2 : ℤ) : ℝ)) * 10^324 < ((M:ℤ):ℝ)^54 := by
      have h0 : ((H ⟨a,b⟩).re^2 + (H ⟨a,b⟩).im^2) * 10^324 < M^54 := h
      have := (Int.cast_lt (R := ℝ)).2 h0
      rw [Int.cast_mul, Int.cast_pow M] at this
      refine lt_of_eq_of_lt ?_ this
      congr 1; norm_num
    rw [e] at h'
    have hMp : (0:ℝ) < ((M:ℤ):ℝ) := by rw [hMr]; positivity
    rw [abs_of_pos hMp] at h'
    generalize ((M:ℤ):ℝ) = m at h' hMp
    have h3 : (‖P.eval z0‖ * 10^162)^2 < 1^2 := by
      have hp : 0 < m^54 := by positivity
      have : m^54 * (‖P.eval z0‖ * 10^162)^2 < m^54 * 1 := by
        calc _ = (m^27 * ‖P.eval z0‖)^2 * 10^324 := by ring
          _ < m^54 := h'
          _ = _ := by ring
      simpa using lt_of_mul_lt_mul_left this hp.le
    have h4 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) h3
    rw [show (1/10^6:ℝ)^27 = 1/10^162 by rw [div_pow, one_pow, ← pow_mul]]
    rw [lt_div_iff₀ (by positivity)]
    exact h4
  obtain ⟨r, hr, hd⟩ := near_root z0 (1/10^6) (by positivity) hn
  refine ⟨r, by rw [← P_eval]; exact hr, ?_, ?_⟩
  · exact lt_of_le_of_lt (Complex.abs_re_le_norm (r - z0)) hd
  · exact lt_of_le_of_lt (Complex.abs_im_le_norm (r - z0)) hd

lemma z0 : ∃ r : ℂ, G 14 r = 0 ∧ |r.re - 4799023/10^7| < 2/10^6 ∧ |r.im - 0/10^7| < 2/10^6 := by
  obtain ⟨r, h0, h1, h2⟩ := root_of_ok (47990231313814784004169402560106826291226494175763252830722997707624492080007021525828420462675251923993088366611981767251069672882578209718135736677174709976148457766289827060155550345685854242360498) (0) (by decide +kernel)
  rw [abs_lt] at h1 h2
  norm_num at h1 h2
  refine ⟨r, h0, ?_, ?_⟩
  · rw [abs_lt]; norm_num; constructor <;> linarith [h1.1, h1.2]
  · rw [abs_lt]; norm_num; constructor <;> linarith [h2.1, h2.2]

lemma z1 : ∃ r : ℂ, G 14 r = 0 ∧ |r.re - 4772330/10^7| < 2/10^6 ∧ |r.im - 2472798/10^7| < 2/10^6 := by
  obtain ⟨r, h0, h1, h2⟩ := root_of_ok (47723301611099679169660206920268472237014725498970227801665979573384155348423113543271352356996899995233479428613551530698989502778420161964921045340841953014510414430282823230222794874528993841124078) (24727981340149955318836104743705556528311107470163450662585963244095869744594269208138231178943501908017932552348317623618815587972521092918660253124650755370612386504618320390938139179390670178773209) (by decide +kernel)
  rw [abs_lt] at h1 h2
  norm_num at h1 h2
  refine ⟨r, h0, ?_, ?_⟩
  · rw [abs_lt]; norm_num; constructor <;> linarith [h1.1, h1.2]
  · rw [abs_lt]; norm_num; constructor <;> linarith [h2.1, h2.2]

lemma z2 : ∃ r : ℂ, G 14 r = 0 ∧ |r.re - 4691353/10^7| < 2/10^6 ∧ |r.im - 6502657/10^7| < 2/10^6 := by
  obtain ⟨r, h0, h1, h2⟩ := root_of_ok (46913530557664616181877199372217426463471328176021979577964290384927480937683388663016067293392993765234050028442563215599823638110148081616532904210046317284790329280356091638438843578666064421214843) (65026572302588256555483956472247782940439915690822898421010620884123868106457679731677434292675542952975060517008008864633437087305369096758309021559047518862511147424965126310817075771591130315856016) (by decide +kernel)
  rw [abs_lt] at h1 h2
  norm_num at h1 h2
  refine ⟨r, h0, ?_, ?_⟩
  · rw [abs_lt]; norm_num; constructor <;> linarith [h1.1, h1.2]
  · rw [abs_lt]; norm_num; constructor <;> linarith [h2.1, h2.2]

lemma z3 : ∃ r : ℂ, G 14 r = 0 ∧ |r.re - 4732243/10^7| < 2/10^6 ∧ |r.im - 4111544/10^7| < 2/10^6 := by
  obtain ⟨r, h0, h1, h2⟩ := root_of_ok (47322435485776932482558365204111239211530465485666275867143320573821568920276067826343008130425143658535596103606097236576254281714141284720951943505833505287430710887944947905243095063770367944250365) (41115440406631055394605049085564462007804341048875943604742856932100328742219417320089903050163334238419280451005899879223727228365929717655314312817768098468016884208006839835334477379123548363640214) (by decide +kernel)
  rw [abs_lt] at h1 h2
  norm_num at h1 h2
  refine ⟨r, h0, ?_, ?_⟩
  · rw [abs_lt]; norm_num; constructor <;> linarith [h1.1, h1.2]
  · rw [abs_lt]; norm_num; constructor <;> linarith [h2.1, h2.2]

def D (p q r : ℂ) : ℝ := (q.re-p.re)*(r.im-p.im) - (q.im-p.im)*(r.re-p.re)

/-- a point strictly inside a triangle with vertices in a convex set is interior to it -/
lemma mem_int (K : Set ℂ) (hK : Convex ℝ K) (a b c p : ℂ) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (h1 : 0 < D a b p) (h2 : 0 < D b c p) (h3 : 0 < D c a p) : p ∈ interior K := by
  rw [mem_interior]
  refine ⟨{q | 0 < D a b q} ∩ {q | 0 < D b c q} ∩ {q | 0 < D c a q}, ?_, ?_, ⟨⟨h1, h2⟩, h3⟩⟩
  · rintro q ⟨⟨q1, q2⟩, q3⟩
    simp only [Set.mem_setOf_eq] at q1 q2 q3
    have hs : D a b q + D b c q + D c a q = D a b c := by unfold D; ring
    have hT : 0 < D a b c := by linarith
    have hT' := hT.ne'
    have hab : 0 < D a b q + D b c q := by linarith
    set x := (D b c q / D a b c) with hx
    set y := (D c a q / D a b c) with hy
    set w := (D a b q / D a b c) with hw
    have hsum : x + y + w = 1 := by rw [hx, hy, hw]; field_simp; linarith
    have x0 : 0 < x := by positivity
    have y0 : 0 < y := by positivity
    have w0 : 0 < w := by positivity
    have hxy : 0 < x + y := by positivity
    have m1 : (x/(x+y)) • a + (y/(x+y)) • b ∈ K := hK ha hb (by positivity) (by positivity) (by field_simp)
    have m2 : (x+y) • ((x/(x+y)) • a + (y/(x+y)) • b) + w • c ∈ K := hK m1 hc hxy.le w0.le hsum
    have e : (x+y) • ((x/(x+y)) • a + (y/(x+y)) • b) + w • c = x • a + y • b + w • c := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hxy.ne', mul_div_cancel₀ _ hxy.ne']
    rw [e] at m2
    convert m2 using 1
    apply Complex.ext
    · simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
      rw [hx, hy, hw]; field_simp; unfold D; ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
      rw [hx, hy, hw]; field_simp; unfold D; ring
  · have c1 : ∀ x y : ℂ, IsOpen {q : ℂ | 0 < D x y q} := by
      intro x y
      apply isOpen_lt continuous_const
      unfold D
      have := Complex.continuous_re; have := Complex.continuous_im
      fun_prop
    exact ((c1 a b).inter (c1 b c)).inter (c1 c a)

lemma inA2 (z : ℂ) (h1 : 0.46 < z.re) (h2 : z.re < 0.49) (h3 : -0.01 < z.im) (h4 : z.im < 0.66) : z ∈ A2 := by
  norm_num at h1 h2 h3 h4
  constructor
  · rw [← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
  · rw [← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]; nlinarith

/-- the orientation determinant is stable under coordinate errors below 2e-6 -/
lemma dpos (p q r : ℂ) (px py qx qy rx ry : ℝ)
    (h : |p.re-px|<2/10^6 ∧ |p.im-py|<2/10^6 ∧ |q.re-qx|<2/10^6 ∧ |q.im-qy|<2/10^6 ∧ |r.re-rx|<2/10^6 ∧ |r.im-ry|<2/10^6)
    (hb : |qx-px| < 1 ∧ |qy-py| < 1 ∧ |rx-px| < 1 ∧ |ry-py| < 1)
    (hd : 2/10^5 < (qx-px)*(ry-py) - (qy-py)*(rx-px)) : 0 < D p q r := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  obtain ⟨b1,b2,b3,b4⟩ := hb
  have key : ∀ u v u' v' : ℝ, |u'| < 1 → |v'| < 1 → |u-u'| < 4/10^6 → |v-v'| < 4/10^6 → |u*v-u'*v'| < 9/10^6 := by
    intro u v u' v' hu hv e1 e2
    have : u*v-u'*v' = (u-u')*(v-v') + (u-u')*v' + u'*(v-v') := by ring
    rw [this]
    have n1 := abs_add_three ((u-u')*(v-v')) ((u-u')*v') (u'*(v-v'))
    simp only [abs_mul] at n1
    have m1 := mul_le_mul e1.le e2.le (abs_nonneg _) (by norm_num)
    have m2 := mul_le_mul e1.le hv.le (abs_nonneg _) (by norm_num)
    have m3 := mul_le_mul hu.le e2.le (abs_nonneg _) (by norm_num)
    norm_num at m1 m2 m3 ⊢
    linarith
  have sub : ∀ x y x' y' : ℝ, |x-x'|<2/10^6 → |y-y'|<2/10^6 → |(x-y)-(x'-y')|<4/10^6 := by
    intro x y x' y' e1 e2
    rw [abs_lt] at *
    norm_num at *
    constructor <;> linarith [e1.1,e1.2,e2.1,e2.2]
  have k1 := key _ _ _ _ b1 b4 (sub _ _ _ _ h3 h1) (sub _ _ _ _ h6 h2)
  have k2 := key _ _ _ _ b2 b3 (sub _ _ _ _ h4 h2) (sub _ _ _ _ h5 h1)
  rw [abs_lt] at k1 k2
  unfold D
  norm_num at k1 k2 hd
  linarith [k1.1, k2.2]

theorem gonchar_conj4_false : ¬ ∀ d : ℕ, 0 < d → ∃ K : Set ℂ, IsClosed K ∧ Convex ℝ K ∧
    ∀ z ∈ A2, G d z = 0 → z ∈ frontier K := by
  intro hall
  obtain ⟨K, hcl, hK, hz⟩ := hall 14 (by norm_num)
  obtain ⟨a, ga, a1, a2⟩ := z0
  obtain ⟨b, gb, b1, b2⟩ := z1
  obtain ⟨c, gc, c1, c2⟩ := z2
  obtain ⟨p, gp, p1, p2⟩ := z3
  have ha : a ∈ frontier K := by
    rw [abs_lt] at a1 a2
    norm_num at a1 a2
    refine hz a (inA2 a ?_ ?_ ?_ ?_) ga <;> norm_num <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have hb : b ∈ frontier K := by
    rw [abs_lt] at b1 b2
    norm_num at b1 b2
    refine hz b (inA2 b ?_ ?_ ?_ ?_) gb <;> norm_num <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have hc : c ∈ frontier K := by
    rw [abs_lt] at c1 c2
    norm_num at c1 c2
    refine hz c (inA2 c ?_ ?_ ?_ ?_) gc <;> norm_num <;> linarith [c1.1, c1.2, c2.1, c2.2]
  have hp : p ∈ frontier K := by
    rw [abs_lt] at p1 p2
    norm_num at p1 p2
    refine hz p (inA2 p ?_ ?_ ?_ ?_) gp <;> norm_num <;> linarith [p1.1, p1.2, p2.1, p2.2]
  have hin : p ∈ interior K := by
    refine mem_int K hK a b c p (hcl.frontier_subset ha) (hcl.frontier_subset hb) (hcl.frontier_subset hc) ?_ ?_ ?_
    · exact dpos a b p _ _ _ _ _ _ ⟨a1,a2,b1,b2,p1,p2⟩ (by norm_num [abs_lt]) (by norm_num)
    · exact dpos b c p _ _ _ _ _ _ ⟨b1,b2,c1,c2,p1,p2⟩ (by norm_num [abs_lt]) (by norm_num)
    · exact dpos c a p _ _ _ _ _ _ ⟨c1,c2,a1,a2,p1,p2⟩ (by norm_num [abs_lt]) (by norm_num)
  exact hp.2 hin
#print axioms gonchar_conj4_false
