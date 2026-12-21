"""Instrument every division in the elementary scalar checks.

Run the same functions, testing the type of each quotient. In particular,
a numerator and denominator both of type int would silently give a float.
"""
import ast
from fractions import Fraction as Q
from pathlib import Path
import sys
import types

ROOT = Path(__file__).resolve().parents[1]
DIVISIONS = []


def rational_quotient(a,b,line):
    z = a/b
    if not isinstance(z,Q):
        raise ArithmeticError(('inexact quotient',line,a,b,z))
    DIVISIONS.append(line)
    return z


class RationalChecks(ast.NodeTransformer):
    def visit_BinOp(self,node):
        self.generic_visit(node)
        if isinstance(node.op,ast.Div):
            return ast.copy_location(ast.Call(ast.Name('rational_quotient',ast.Load()),
                                     [node.left,node.right,ast.Constant(node.lineno)],[]),node)
        return node

    def visit_AugAssign(self,node):
        self.generic_visit(node)
        if isinstance(node.op,ast.Div):
            assert isinstance(node.target,ast.Name)
            arg = ast.Name(node.target.id,ast.Load())
            call = ast.Call(ast.Name('rational_quotient',ast.Load()),
                            [arg,node.value,ast.Constant(node.lineno)],[])
            return ast.copy_location(ast.Assign([node.target],call),node)
        return node


def load(path):
    txt = (ROOT/path).read_text(encoding='utf-8')
    tree = ast.parse(txt)
    for n in ast.walk(tree):
        if isinstance(n,ast.Constant) and isinstance(n.value,float):
            raise AssertionError((path,n.lineno,n.value))
    tree = ast.fix_missing_locations(RationalChecks().visit(tree))
    name = Path(path).stem
    mod = types.ModuleType(name)
    mod.rational_quotient = rational_quotient
    sys.modules[name] = mod
    exec(compile(tree,str(path),'exec'),mod.__dict__)
    return mod


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    load('selector/combined.py').check()
    load('selector/gap.py').run()
    load('selector/clique.py').run()
    load('selector/entropy.py').main()
    load('selector/exterior.py').checks()
    load('boundary/small.py').replay()
    load('boundary/tail.py').check()
    load('chord/four_scalar.py').scalar_checks()
    print('PASS',len(DIVISIONS),'scalar divisions were exact')
