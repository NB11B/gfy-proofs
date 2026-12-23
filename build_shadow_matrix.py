#!/usr/bin/env python3
"""Build the 36-entry ordered matrix and check the fan ablation witnesses."""
from csv import DictWriter
from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path
from unittest.mock import patch

from elementary_shadow_macros import (Difference, Live, Quotient, check_recipes,
                                      check_live_returns, fan, graft, read, signed)
import elementary_shadow_macros as arithmetic
import shadow_operator_map as graph
import shadow_complex_eml as calculator_port


@dataclass(frozen=True)
class Row:
    group: str
    name: str
    recipe: str
    d: str
    t: str
    b: str
    r: str
    retain: str
    guard: str
    nob: str = "BLOCK"


S, C, U, V = "Input", "Constant", "Unary", "Binary"
F, A, N, KEEP = "F", "F + scale", "—", "KEEP"
ROWS = (
    Row(S,"x","Read input port x",N,N,N,N,"Exact input + x identity","Typed input",KEEP),
    Row(S,"y","Read input port y",N,N,N,N,"Exact input + y identity","Typed input",KEEP),
    Row(C,"1","Load distinguished unit",N,N,N,N,"Unit/seed identity","Declared seed",KEEP),
    Row(C,"−1","Load 1 → NEG sign-port permutation",N,N,N,N,"Sign lane and unit identity","Declared signed ports",KEEP),
    Row(C,"2","Load 1 → D","D",N,N,N,"Binary source receipt when undo is wanted","One live seed",KEEP),
    Row(C,"i","Place 1 on imaginary port, 0 on real port",N,N,N,N,"Oriented real/imaginary roles","Declared complex chart",KEEP),
    Row(C,"e","Load 1 → EX(1)",A,F,"Bind terms and sum","Rctrl at exp(1)","Terms, tail, range shift and bound","Positive tolerance; verified recurrence"),
    Row(C,"π","H(1), Q(1,3) → AT at each → ADD → DOUBLEVAL twice","D/F","T for 3/F","Bind arctan terms and sum",N,"Arctan tail, π identity, phase witness","Two positive angles whose sum is π/4"),
    Row(U,"exp","EX(z)",A,F,"Bind magnitude and phase","Rctrl tested at exp(1)","Bounds, halving depths, exact phase if known","Exact quarter turn needs phase receipt"),
    Row(U,"ln","LG(z)",A,"T for 3/F","Bind norm, modulus and argument",N,"Norm >0 witness, cut side, phase if exact","z≠0; unresolved cut/origin enclosure refused"),
    Row(U,"inv","Rational: swap numerator/denominator. Complex: Q(1,z)",F,F,"Complex norm and conjugate only",N,"Ordered fraction fields or complex norm","Nonzero divisor certified","Rational KEEP / complex BLOCK"),
    Row(U,"half","H(z): D on each denominator packet","D",N,N,N,"Numerator, doubled denominator and phase q→q/2 if certified","Existing denominator nonzero",KEEP),
    Row(U,"minus","NEG(z): swap sign ports",N,N,N,N,"Lane identities and phase q→−q if certified","Fixed sign interface",KEEP),
    Row(U,"sqrt","If proved zero, emit zero value; else LG → H → EX",A,"T for 3/F","Bind log and phase to root recipe",N,"Exact zero witness or principal phase","Proof for zero; otherwise LG guard","Proved zero KEEP / nonzero BLOCK"),
    Row(U,"sqr","Bind z to both product inputs → M(z,z)",F,F,"Bind both uses and signed cross terms",N,"Shared input, sign lanes, product template","Typed template copies, not duplicate live ownership"),
    Row(U,"σ","NEG(z) → EX → ADD(1,·) → Q(1,·)",A,F,"Bind 1 and exp, then quotient ports",N,"Denominator and exp certificate","1+exp(-z) separated from zero"),
    Row(U,"sin","M(i,z)=u → EX(u), EX(NEG(u)) → SUB → Q(·,2i)",A,F,"Bind opposite exps and coordinate roles",N,"Paired exponents, signs, i orientation","EX guards; 2i≠0"),
    Row(U,"cos","M(i,z)=u → EX(u), EX(NEG(u)) → ADD → H",A,F,"Bind opposite exps and sum",N,"Paired exponents and signed components","EX guards"),
    Row(U,"tan","SIN(z), COS(z) → Q(SIN,COS)",A,F,"Bind trig branches and quotient ports",N,"Common argument and cosine witness","Cosine enclosure excludes zero"),
    Row(U,"arcsin","M(x,x) → SUB(1,·) → SQRT=s; M(i,x) → ADD(s,·) → LG → IM",A,"T for 3/F","Bind radius, x and oriented i",N,"Real guard, nonnegative root, principal argument","Real −1 ≤ x ≤ 1"),
    Row(U,"arccos","M(x,x) → SUB(1,·) → SQRT=s; M(i,s) → ADD(x,·) → LG → IM",A,"T for 3/F","Bind x, root and oriented i",N,"Upper-half-plane construction and cut proof","Real −1 ≤ x ≤ 1"),
    Row(U,"arctan","M(i,x) → ADD(1,·) → LG → IM",A,"T for 3/F","Bind real 1 and oriented imaginary operand",N,"Realness and right-half-plane chart","Real x"),
    Row(U,"sinh","EX(z), EX(NEG(z)) → SUB → H",A,F,"Bind opposite exponentials and difference",N,"Paired exponents and subtraction order","EX guards"),
    Row(U,"cosh","EX(z), EX(NEG(z)) → ADD → H",A,F,"Bind opposite exps and sum",N,"Paired exponents","EX guards"),
    Row(U,"tanh","SINH(z), COSH(z) → Q(SINH,COSH)",A,F,"Bind branches and denominator",N,"Common input and denominator witness","Cosh enclosure excludes zero"),
    Row(U,"arsinh","M(x,x) → ADD(·,1) → SQRT=s → ADD(x,s) → LG",A,"T for 3/F","Bind x and positive root",N,"Realness and positivity of log operand","Real x; certify LG domain"),
    Row(U,"arcosh","SUB(x,1), ADD(x,1) → SQRT each → M → ADD(x,·) → LG",A,"T for 3/F","Bind both roots and x",N,"Real order guard, zero-root endpoint","Real x ≥ 1"),
    Row(U,"artanh","ADD(1,x), SUB(1,x) → Q → LG → H",A,"T for 3/F","Bind fractions and log operand",N,"Positivity and denominator witness","Real −1 < x < 1"),
    Row(V,"+","Cross-products M(a,d), M(c,b) → like-lane B; M(b,d) as denominator",F,F,"Group both signed contributions and denominator",N,"Both sources, sign lanes, common denominator; add certified phases if both known","Nonzero input denominators"),
    Row(V,"−","NEG(second input) → ADD(first,second)",F,F,"Same as +; keep sign ports",N,"Operand order and cancelling contributions; subtract certified phases if both known","Nonzero denominators"),
    Row(V,"×","Bind template y → replay at each active socket of x → group signed products",F,F,"Bind template, sockets and sign lanes",N,"Template, fresh socket identities, signs","Dependent substitution, not a bounded fan word"),
    Row(V,"/","Rational: swap divisor ports → M. Complex: conjugate → M(z,conj w), norm(w) → Q per coordinate",F,F,"Bind quotient ports and complex norm",N,"Divisor identity and nonzero witness","Denominator or norm excludes zero"),
    Row(V,"logₓ(y)","LG(y), LG(x) → Q(LG(y),LG(x))",A,"T for 3/F","Bind ordered log outputs",N,"Base/argument roles and nonzero log(base)","Real x,y>0 and x≠1"),
    Row(V,"pow","LG(x) → M(y,·) → EX",A,"T for 3/F","Bind selected log and exponent",N,"Branch, exponent, exact quarter-turn witness if available","Principal recipe excludes zero base"),
    Row(V,"avg","ADD(x,y) → H",F+" + D",F,"Bind both operands at add",N,"Both inputs and halving interface","Typed arithmetic ports"),
    Row(V,"hypot","M(x,x), M(y,y) → ADD → SQRT",A,"T for 3/F","Bind squares and root branch",N,"Real inputs, nonnegative branch, zero case","Real x,y"),
)

HEADER = """# Elementary operator matrix

The working calculator list has **34 named entries and 2 input ports**. Each row separates ordered composition, primitive use, retained information and guards. Here D, T, B and R mean Double, Triple, Bond and receipt-checked Return. A calculator entry is a recipe, not a free commutative combination of letters.

This is a shadow lowering of the arithmetic recipes and a dependency map for the exact fractional analytic backend. It does **not** claim that every complex calculator expression has already been executed as a native live graph of D/T/B/R events.

## Ordered building blocks

An arrow means the preceding result feeds the next step. A comma lists the inputs required by the next operation. A literal, port permutation, readout or guard is not silently counted as one of the primitives.

| Macro or marking | Ordered expansion |
|---|---|
| F in a D/T column | Operand-dependent fan instantiation. Replay a compiled fan from root to nested branches. A site can use binary or ternary expansion according to the input plan. It is not a claim that both fire on every input. |
| NEG, IM | Fixed sign-port exchange and fixed imaginary projection. No new B. |
| H, DOUBLEVAL | H applies D to each signed-rational coordinate's denominator. DOUBLEVAL applies D to its numerator. Neither is R on an arbitrary packet. |
| ADD, SUB | Add signed integer values by like-lane B. For fractions, cross-multiply before the numerator bind and retain the common denominator. SUB exchanges the second operand's sign lanes before ADD. |
| M | Prebind operand ports → replay y's template at each unit of x → bind signed cross terms. Complex multiplication groups four signed scalar products into real and imaginary roles. |
| Q | Reciprocal by swapping ordered fraction ports, with nonzero guard → M. For complex division, bind the conjugate and squared norm. Q is not R. |
| EX | Exact dyadic range reduction → certified exponential sum on the real part → restore scale by squaring or reciprocal → certify sine and cosine on the imaginary part → bind coordinates. A proved half-integer multiple of π selects an exact quarter turn rather than a series for that angle. |
| LG | Bind squared norm → certify positive norm → exact log series and half scaling → select certified phase chart → bind modulus and phase. Log uses a rational odd-term sum with exact tail and dyadic shift. |
| AT | Certified chart reduction → alternating sum → checked residual → restore chart. The π recipe uses the small-angle instances 1/2 and 1/3, so it does not call π to compute itself. |
| SQRT | Proved zero gives zero. Otherwise LG → H → EX on the principal branch. |
| Rctrl | Optional link to the separate live comparison/return controller. Its complete adaptive graph stop was tested for exp(1), not for every analytic row. The existing rational checker works without this live control path. |

A live return closes the **actual** terminal fan on its receipt, provided no surviving bond touches the deleted cohort. Equal values do not imply equal receipts. Each new fan creates its receipt without an added B. Ports and admissible guards are part of the recipe interface.

A phase receipt q means the exact equality Im(z) = qπ, not that the angle of z is necessarily qπ. Known phases add, subtract, or scale by a known real rational. A missing phase is not reconstructed from a narrow interval. For example a quarter-turn exponential reads the exact integer residue of 2q modulo 4 when 2q is integral.

## Composition matrix
"""

ABLATION = """## Removal matrix

The columns remove one primitive at a time. Do not read across a row as a promise that simultaneous deletions compose.

- **No D — P:** Recompile the value with ternary fans. An even positive target needs one parked leaf, retained but outside its active readout. This does not reproduce a native binary event, its receipt, or its live resource use. KEEP means no D site in the listed recipe.
- **No T — DD:** Replace a native triple by D followed by a D on a prebound child. The three-leaf value is the same. The inverse schedule has two genuine returns, inner before outer, not one fabricated T receipt. KEEP means no T site in the listed recipe.
- **No B — BLOCK:** The listed recipe depends on a missing bind. This is not a theorem excluding every alternate encoding. KEEP preserves a listed recipe with only pre-existing ports and no new bind. In particular, scalar reciprocal is a port swap, while the listed complex reciprocal builds a norm.
- **No R — KEEP (value):** The exact calculator's value and interval certificates still run in the supplied arithmetic/checker profile. They do not call a live R. This does not preserve the live return control, rollback or receipt-mediated effects below. Inverse and division are numerical recipe names, not native returns.

D/T replacements are justified by count preservation and tested fan constructions. Their applicability to compound recipes is conditional on the displayed ports, guards and retained views. This is not a claimed end-to-end graph-level ablation of the complex calculator.
"""

TAIL = """## Structural controls

These rows are separate from the 36-entry calculator inventory. They distinguish a numerical replacement from preservation of the actual event.

| Recipe | Order and retention | No D | No T | No B | No R |
|---|---|---|---|---|---|
| Single binary fan and undo | D → R on the actual binary receipt | Native receipt unavailable; T plus parking changes event shape | Unchanged | Unchanged unless an external hold was required | Undo blocked |
| Single ternary fan and undo | T → R on the actual ternary receipt | Unchanged | DD and two real returns recover the source, not the single event receipt | Same caveat | Undo blocked |
| Five units and undo | T → T on a prebound arm; R inner → R outer | Unchanged | Four D events give five; different inverse trace | Unchanged for supplied template | Build survives; undo blocked |
| Bond chooses return order | Build fans → B holds the second, owned by the first → R first → R second | Analogous count rebuild is not the same cohort | Same if native T cohort required | Held-first priority not forced | Neither return executes |
| Exact adaptive stop for exp(1) | Supply cross-product rails → B matches obligations → R releases them → selected exit | Uses binary tokens; no live recompile verified | No native T fan used | Erasure opens both exits | Live stop cannot fire |
| Shared-contact commit through rewind | B all three incidences to one slot → match prebound target → R/rewind carries successful receipt → authorize holder on terminal cursor T | Tape-rule ablation not tested | Tape-rule ablation not tested; cursor T is not Triple | No bound holder authority in this recipe | No return receipt to carry the new holder |

## Exact limits and verification

For one seed, a full fan with no D has **odd total cardinality** because each T adds two leaves. The ternary-only compiler therefore exposes an even target by retaining exactly one parked leaf. An odd target needs none. This is optimal for this class of one-seed templates. The all-D plan uses n−1 binary events for a target of n active leaves. Event identity is separate from leaf count. The replay rejects both omitting the parked child from a native T return and pretending two D events were one T.

A structural B-free restriction can also be proved on initially separate input components: local D/T expand inside one component and ordinary R contracts inside one component. Without an interface that silently gathers components, none creates the cross-component incidence required by the listed joint output. This says nothing against a scalar readout that an outside observer independently adds.

The builder verifies the 6 constants, 20 unary functions, 8 binary operators and 2 input ports, runs the original exact reference calculator with the available live R entry points disabled, and checks both fan ablations for the integer targets 1–256 using actual fan allocations and receipts. It also disables the arithmetic B constructor while checking the fixed sign/half/scalar-reciprocal interfaces and the failure of ordinary signed addition. Analytic guards remain scoped to the stated real inverse domains and principal complex charts. No claim is made about every EML-only program at the branch cut, general complex inverse-trig coverage, or completeness for all mathematics.

Sources

- [Table 1, attached EML paper](https://chatgpt.com/library?file_id=libfile_fde3_f-ca728d57e16881918fd620ec20e41974_56a3e4cc0df88191bf073abf91db6e44&account_id=personal)
- [Elementary shadow arithmetic catalog](https://chatgpt.com/library?file_id=libfile_fde3_f-51308419a9008191a5e180a5f2bd0ec3_56a3e4cc0df88191bf073abf91db6e44&account_id=personal)
- [Exact complex calculator](https://chatgpt.com/library?file_id=libfile_fde3_f-d03e869bcd80819196a7f58b3037a12d_56a3e4cc0df88191bf073abf91db6e44&account_id=personal)
- [Structural comparison and stop replay](https://chatgpt.com/library?file_id=libfile_fde3_f-abddad91bd18819180abfcd16958daf3_56a3e4cc0df88191bf073abf91db6e44&account_id=personal)
- [Shared-contact commit replay](https://chatgpt.com/library?file_id=libfile_fde3_f-91028ae4d0d08191b540c45584e4b376_56a3e4cc0df88191bf073abf91db6e44&account_id=personal)
"""


def fields(row):
    return dict(group=row.group,operator=row.name,ordered_recipe=row.recipe,
        Double=row.d,Triple=row.t,Bond=row.b,Return=row.r,retain=row.retain,
        guard=row.guard,remove_D=KEEP if row.d==N else "P",
        remove_T=KEEP if row.t==N else "DD",remove_B=row.nob,
        remove_R="KEEP value; live stop not retained" if row.r!=N else "KEEP value")


def table(data,cols,head):
    def cell(s): return str(s).replace("|","\\|")
    return "\n".join(("| "+" | ".join(head)+" |",
                     "| "+" | ".join("---" for _ in cols)+" |",
                     *("| "+" | ".join(cell(r[k]) for k in cols)+" |" for r in data)))


def emit():
    data = tuple(map(fields,ROWS))
    with Path("shadow_elementary_matrix.csv").open("w",encoding="utf-8",newline="") as f:
        writer = DictWriter(f,fieldnames=list(data[0]))
        writer.writeheader()
        writer.writerows(data)
    sections = []
    for group in (S,C,U,V):
        subset = [r for r in data if r["group"]==group]
        sections.append("### "+group+"\n\n"+table(subset,
            ("operator","ordered_recipe","Double","Triple","Bond","Return","retain","guard"),
            ("Entry","Order","D","T","B","R","Retain","Guard")))
    text = HEADER+"\n"+"\n\n".join(sections)+"\n\n"+ABLATION+"\n"
    text += table(data,("operator","remove_D","remove_T","remove_B","remove_R"),
                  ("Entry","No D","No T","No B","No R"))+"\n"+TAIL
    Path("shadow_elementary_matrix.md").write_text(text,encoding="utf-8")


def all_d(n):
    if n == 1:
        return "live"
    return all_d(n//2),all_d(n-n//2)


def all_t_odd(n):
    assert n>0 and n%2
    if n == 1:
        return "live"
    q,r = divmod((n-3)//2,3)
    return tuple(all_t_odd(1+2*(q+(i<r))) for i in range(3))


def park_last(plan):
    if plan == "live":
        return "park"
    return (*plan[:-1],park_last(plan[-1]))


def only_t(n):
    return all_t_odd(n) if n%2 else park_last(all_t_odd(n+1))


def realize(world,v,plan,permitted):
    if isinstance(plan,str):
        assert plan in ("live","park")
        return ({v},set()) if plan=="live" else (set(),{v})
    arity = len(plan)
    assert arity in permitted
    exposed,parked=set(),set()
    for child,sub in zip(world.split(v,arity),plan):
        a,b = realize(world,child,sub,permitted)
        exposed.update(a)
        parked.update(b)
    return exposed,parked


def ablation_checks():
    for n in range(1,257):
        assert read(fan(n)) == n
        for plan,sizes,expected_park in ((all_d(n),{2},0),(only_t(n),{3},1-n%2)):
            w = Live()
            root = w.seed()
            visible,parked = realize(w,root,plan,sizes)
            assert len(visible)==n and len(parked)==expected_park
            assert not visible & parked
            assert w.terminal==visible | parked
            if n==2 and sizes=={3}:
                assert not w.return_fan(root,visible), "parked child cannot be omitted"
            if n==3 and sizes=={2}:
                assert not w.return_fan(root,visible), "cannot invent a T receipt"
            assert w.return_plan(root) and w.terminal=={root}
    print("Checked both fan replacements on 1..256, including actual live returns.")
    print("A parked child cannot be omitted from R; two D events cannot impersonate a T receipt.")


class DisabledPrimitive(Exception):
    pass


def disabled(*args,**kwargs):
    raise DisabledPrimitive


def check_no_b():
    tests = 0
    with patch.object(arithmetic,"bind",disabled):
        for n in range(-4,5):
            for d in (-3,-2,-1,1,2,3):
                x = Quotient(signed(n),signed(d))
                flipped = Quotient(x.numerator.neg(),x.denominator)
                y = x.denominator
                half = Quotient(x.numerator,Difference(graft(y.plus,fan(2)),graft(y.minus,fan(2))))
                assert (flipped.value(),half.value()) == (-Q(n,d),Q(n,2*d))
                if n:
                    assert x.reciprocal().value() == Q(d,n)
                try:
                    x.add(x)
                except DisabledPrimitive:
                    pass
                else:
                    raise AssertionError("listed signed addition escaped the B gate")
                tests += 1
    print(f"No B: {tests} scalar port tests passed; listed addition was blocked.")


if __name__ == "__main__":
    assert [sum(r.group==g for r in ROWS) for g in (S,C,U,V)] == [2,6,20,8]
    assert len(set(r.name for r in ROWS)) == len(ROWS) == 36
    emit()
    ablation_checks()
    check_recipes()
    check_live_returns()
    check_no_b()
    with patch.object(Live,"return_fan",disabled),patch.object(Live,"return_plan",disabled), \
         patch.object(graph.State,"pop",disabled):
        calculator_port.checks()
    print("The 34-entry calculator regression ran with the live R entry points disabled.")
    print("36 entries emitted with order, retained information, guard and four deletion columns.")
    print("PASS")
