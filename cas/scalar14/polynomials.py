"""Inert polynomial input and sparse exact arithmetic in SymPy rings.

The reader accepts integers, declared symbols, + - * / ^ ** and parentheses.
Division is permitted only by a nonzero rational constant. It executes no code.
Large expanded certificates are accumulated term by term, without building a
deep expression tree or a global rational-function denominator.
"""
import re
import hashlib
from sympy.polys.rings import ring
from sympy import QQ


class PolynomialReader:
    def __init__(self,names):
        self.ring,*self.gens=ring(','.join(names),QQ)
        self.names=dict(zip(names,self.gens))

    def __call__(self,text):
        if isinstance(text,int):return self.ring(text)
        pattern=re.compile(r'\s*(\*\*|[A-Za-z][A-Za-z0-9_]*|\d+|[+*/^()\-])')
        position=0;tokens=[]
        while position<len(text):
            match=pattern.match(text,position)
            if not match:
                if not text[position:].strip():break
                raise ValueError('Invalid polynomial token at '+str(position))
            tokens.append(match[1]);position=match.end()
        tokens.append(None);i=0
        def atom():
            nonlocal i
            token=tokens[i];i+=1
            if token=='(':
                value=addition()
                if tokens[i]!=')':raise ValueError('Unbalanced polynomial')
                i+=1
            elif token in self.names:value=self.names[token].copy()
            elif token is not None and token.isdigit():value=self.ring(int(token))
            else:raise ValueError('Undeclared polynomial atom: '+str(token))
            if tokens[i] in ('^','**'):
                i+=1;power=tokens[i];i+=1
                if power is None or not power.isdigit():raise ValueError('Nonnegative integer power required')
                value=value**int(power)
            return value
        def product():
            nonlocal i
            sign=1
            while tokens[i] in ('+','-'):
                if tokens[i]=='-':sign=-sign
                i+=1
            value=atom()*sign
            while tokens[i] in ('*','/'):
                op=tokens[i];i+=1;right=atom()
                if op=='*':value=value*right
                else:
                    if not right or any(any(m) for m in right):raise ValueError('Only rational constant division is allowed')
                    value=value.quo_ground(right.get((0,)*len(self.gens)))
            return value
        def addition():
            nonlocal i
            value=product()
            while tokens[i] in ('+','-'):
                sign=1 if tokens[i]=='+' else -1;i+=1;term=product()
                for monomial,coefficient in term.items():
                    coefficient=value.get(monomial,QQ.zero)+sign*coefficient
                    if coefficient:value[monomial]=coefficient
                    else:value.pop(monomial,None)
            return value
        value=addition()
        if tokens[i] is not None:raise ValueError('Unused polynomial input')
        return value


def list_items(text):
    """Split an inert Wolfram List, preserving nested mathematical strings."""
    text=re.sub(r'\(\*.*?\*\)','',text,flags=re.S).strip()
    if not(text.startswith('{') and text.endswith('}')):raise ValueError('Expected List')
    depth=0;start=1;items=[]
    for i,char in enumerate(text[1:-1],1):
        if char in '{([':depth+=1
        elif char in '})]':depth-=1
        elif char==',' and depth==0:items.append(text[start:i].strip());start=i+1
    if depth:raise ValueError('Unbalanced List')
    items.append(text[start:-1].strip())
    return items if items!=[''] else []


def canonical(poly):return tuple(sorted((m,str(c)) for m,c in poly.items()))
def poly_hash(poly):return hashlib.sha256(repr(canonical(poly)).encode('ascii')).hexdigest()
def denominator_key(ds):return tuple(sorted(canonical(d) for d in ds))


def accumulate(target,key,value):
    if key not in target:target[key]=value.copy();return
    acc=target[key]
    for monomial,coefficient in value.items():
        coefficient=acc.get(monomial,QQ.zero)+coefficient
        if coefficient:acc[monomial]=coefficient
        else:acc.pop(monomial,None)


def grouped(terms,reader):
    result={}
    for numerator,denominators in terms:
        num=numerator.copy();ds=[]
        for den in denominators:
            if not den or max(map(sum,den))!=1:raise ValueError('Expected nonzero linear denominator')
            coefficient=den.LC
            ds.append(den.quo_ground(coefficient));num=num.quo_ground(coefficient)
        accumulate(result,denominator_key(ds),num)
    return result
